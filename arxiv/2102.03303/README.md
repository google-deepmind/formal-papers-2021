# Length of a Full Steiner Tree as a Function of Terminal Coordinates (`arXiv:2102.03303v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Alexei Yu. Uteshev and Elizaveta A. Semenova, *"Length of a Full Steiner Tree as a Function of Terminal Coordinates"*, formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and all declarations isolated in `namespace Papers.arxiv_2102_03303`.

## Source & Attribution

- **Title**: *Length of a Full Steiner Tree as a Function of Terminal Coordinates*
- **Author(s)**: Alexei Yu. Uteshev, Elizaveta A. Semenova
- **Copyright**: Copyright © 2021 Alexei Yu. Uteshev, Elizaveta A. Semenova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.03303v1 (`arXiv:2102.03303v1`, 2021-02-05); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`Steiner_length_US2021.tex`, `arXiv:2102.03303v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Representations

- **Canonical representations**: Planar points are modeled on `EuclideanSpace ℝ (Fin 2)` and bridged to `ℂ` via `planarToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` (reusing `EuclideanGeometry.planarComplexEquiv` from `PaperLib.Geometry.Euclidean.VisibilityReflection`). Combinatorial Steiner and Weber networks are modeled on `SimpleGraph (Fin n ⊕ ι)` (`SimpleGraph.IsTree`). Differentiability of Euclidean distance at non-coincident points uses `EuclideanGeometry.hasFDerivAt_dist_left`.
- **Source figures**: Figures 1–12 of the arXiv preprint (`arXiv:2102.03303v1`) were consulted during formalization to verify tree topologies, orientation conventions, weight-triangle angle labelings, and Steiner/facility coordinates.

## Module Architecture

| Module | Mathematical Content |
| :--- | :--- |
| [`PlanarFoundations.lean`](Papers/arxiv_2102_03303/PlanarFoundations.lean) | `planarToComplex` (reusing `EuclideanGeometry.planarComplexEquiv`), `clockwiseAngle`, $6$th/$3$rd roots of unity (Eqs. (1.2)–(1.3)), Ptolemy's inequality and Theorem 1.1 (`cospherical_iff_ptolemy`), Torricelli–Simpson construction (`torricelliAuxPoint`, `dist_torricelliAuxPoint_eq_add_dist`, Eqs. (2.1)–(2.2)), closed complex Steiner point (`steinerPointComplex`, `steinerPointPlanar_spec`), Section 6, item 1 check, and 4-terminal Melzak identities (Eq. (2.3)) |
| [`FullSteinerTree.lean`](Papers/arxiv_2102_03303/FullSteinerTree.lean) | `IsFullSteinerTree`, `card_steiner_eq` (`Fintype.card ι = n - 2`), `steinerTreeLength`, terminal unit directions `terminalDir` (Eq. (3.1)), walk $6$th-root spacing `terminalRoot`, cherry existence (`exists_steiner_cherry`), and length-/root-preserving Melzak reduction (`exists_melzak_reduction`, Eq. (3.3)) |
| [`SteinerLengthTheorem.lean`](Papers/arxiv_2102_03303/SteinerLengthTheorem.lean) | Theorem 3.1 / Eq. (3.2) (`steinerTreeLength_eq_norm_sum`), Maxwell force-balance formula (`steinerComplexSum_eq_length_mul_terminalDir`), Corollaries 3.1 (`sum_terminalRoot_eq_zero`), 3.2 (`steinerComplexSum_affine_invariant`, `exists_rotation_steinerComplexSum_real`), and 3.3 (`steinerTreeLength_eq_sqrt_real_coords`, `steinerTreeLength_eq_sqrt_inner`, real-part counterexample), and Section 6, item 2 knapsack lower bound (`sInf_balancedSixthRootTuple_le_steinerTreeLength`) |
| [`SteinerExamples.lean`](Papers/arxiv_2102_03303/SteinerExamples.lean) | Concrete `IsFullSteinerTree` constructions, exact radical lengths, numerical enclosures, and Example 4.2 discrepancy witnesses for Examples 2.1, 2.2 (plus Corollary 3.2 rotation `ex1Rotation`), 4.1, and 4.2 |
| [`WeberGeometry.lean`](Papers/arxiv_2102_03303/WeberGeometry.lean) | Multifacility/unifacility/bifacility Weber objectives (`weberCost`, `unifacilityWeberCost`, `bifacilityWeberCost`, Eq. (1.1) discrepancy witness), weight triangles `IsWeightTriangle`, Launhardt–Pick weighted Ptolemy optimality (`weighted_ptolemy_ineq`, `cospherical_iff_weighted_ptolemy`), bifacility-vs.-unifacility strict cost comparison (`bifacilityWeberCost_lt_unifacility_of_pick`), and trigonometric cost formulas (Eqs. (5.11)–(5.12)) |
| [`WeberEquilibrium.lean`](Papers/arxiv_2102_03303/WeberEquilibrium.lean) | Fréchet-gradient equilibrium (`facility_equilibrium_of_isLocalMin`), optimality-to-equilibrium bridges (`IsEquilibriumWeberNetwork.of_isLocalMin_facilities`, `of_isGlobalMin_facilities`), Theorem 5.1 / Eqs. (5.13)–(5.14) (`IsEquilibriumWeberNetwork.cost_eq_norm_sum`, `weighted_dir_sum_eq_zero`, `thWeberC_of_isGlobalMin_fullTopology`), weighted affine invariance and positivizing rotation, $n$-terminal unifacility (Eq. (5.17), `unifacility_cost_eq_norm_sum`), and Pick cherry reduction (`pick_cherry_reduction`, `pick_cherry_reduction_dichotomy`) |
| [`WeberExamples.lean`](Papers/arxiv_2102_03303/WeberExamples.lean) | Concrete Pick circumcircle intersections, global optimality, `IsEquilibriumWeberNetwork` certificates, bifacility-vs.-unifacility strict comparison (`exWeber4_bifacility_lt_unifacility`), trigonometric/radical cost formulas, and source-discrepancy witnesses for Examples 5.1, 5.2, and 5.3 |
| [`../arxiv_2102_03303.lean`](Papers/arxiv_2102_03303/) | Umbrella module re-exporting all seven formalization modules |

## Paper-to-Lean Correspondence

| Paper Reference (`Steiner_length_US2021.tex`) | Lean Declaration(s) (`Papers.arxiv_2102_03303`) |
| :--- | :--- |
| Section 1, Eq. (1.1) | `weberCost`, `weberCostPrinted`, `weberCostPrinted_lt_weberCost_two`, `weberCostPrinted_two_erratum_witness` |
| Section 1, Eqs. (1.2)–(1.3) | `sixthRoot`, `thirdRoot`, `sixthRoot_pow_six`, `thirdRoot_pow_three` |
| Section 1, Theorem 1.1 (Ptolemy) | `planar_mul_dist_le_mul_dist_add_mul_dist`, `IsConvexPlanarQuad`, `cospherical_iff_ptolemy` |
| Section 2, Eqs. (2.1)–(2.2) | `torricelliAuxPoint`, `dist_torricelliAuxPoint_eq_add_dist`, `dist_torricelliAuxPoint_eq_norm_thirdRoot` |
| Section 2, Example 2.1 | `length_example_three_terminals`, `isFullSteinerTree_ex0`, `ex0_length_and_steinerPoint_bounds` |
| Section 2, Eq. (2.3) and alternative $\tilde{\mathfrak{L}}$ | `norm_torricelliAuxComplex_sub_eq`, `norm_torricelliAuxComplex_alt_eq` |
| Section 2, Example 2.2 | `length_example_four_terminals`, `isFullSteinerTree_ex1`, `ex1_edge_lengths`, `ex1_terminalRoots_and_length` |
| Section 3, Eqs. (3.1) and (3.3) | `terminalDir`, `terminalRoot`, `melzakAuxPoint`, `exists_melzak_reduction` |
| Section 3, Theorem 3.1, Eq. (3.2) | `steinerTreeLength_eq_norm_sum`, `steinerTreeLength_eq_norm_sum_first`, `steinerComplexSum_eq_length_mul_terminalDir` |
| Section 3, Corollary 3.1 | `sum_terminalRoot_eq_zero` |
| Section 3, Corollary 3.2 & Example 2.2 rotation | `steinerComplexSum_affine_invariant`, `exists_rotation_steinerComplexSum_real`, `ex1_rotation_steinerComplexSum_pos_real` |
| Section 3, Corollary 3.3 (real coordinates) | `terminalRoot_re_mem`, `steinerTreeLength_eq_sqrt_real_coords`, `steinerTreeLength_eq_sqrt_inner`, `terminalRoot_symmetricFourSteiner_re_notMem` |
| Section 4, Example 4.1 | `isFullSteinerTree_exSt5`, `exSt5_terminalRoots_and_length` |
| Section 4, Example 4.2 | `isFullSteinerTree_exSt6`, `exSt6_terminalRoots_and_length`, `exSt6_erratum_printed_length`, `exSt6_erratum_printed_S3` |
| Section 5, Eqs. (5.1)–(5.7) | `unifacilityWeberCost_three_ge`, `unifacilityWeberCost_three_min_of_cospherical`, `launhardtAuxPoint`, `weightHeronK`, `weightAngleCos`, `weightAngleSin`, `dist_left_launhardtAuxPoint`, `dist_right_launhardtAuxPoint`, `launhardt_three_cost_eq_norm_trig` |
| Section 5, Example 5.1 | `exft0_pick_geometry`, `exft0_global_min_and_cost`, `exft0_equilibrium_angles` |
| Section 5, Eq. (5.8), Remark (lines 613–614), Eqs. (5.11)–(5.12) | `bifacilityWeberCost_ge`, `bifacilityWeberCost_min_of_cospherical`, `bifacilityWeberCost_lt_unifacility_of_pick`, `launhardt_four_cost_eq_norm_trig`, `launhardt_four_cost_eq_norm_uniform_trig` |
| Section 5, Example 5.2, Eqs. (5.9)–(5.10) | `exWeber4_pick_optimality_and_equilibrium`, `exWeber4_bifacility_lt_unifacility`, `exWeber4_cost_formulas`, `exWeber4_erratum_printedW2_not_optimal` |
| Section 5, Theorem 5.1, Eqs. (5.13)–(5.14) | `IsEquilibriumWeberNetwork.weighted_dir_sum_eq_zero`, `IsEquilibriumWeberNetwork.cost_eq_norm_sum`, `thWeberC_of_isGlobalMin_fullTopology`, `IsEquilibriumWeberNetwork.comp_affine`, `pick_cherry_reduction` |
| Section 5, Example 5.3, Eqs. (5.15)–(5.16) | `ex5t3f_phantom_lower_bound`, `ex5t3f_cost_trig_and_radicals`, `ex5t3f_global_min_and_equilibrium`, `ex5t3f_errata_counterexamples`, `ex5t3f_erratum_printed_reduced_cost` |
| Section 5, Eq. (5.17) | `unifacility_isEquilibriumWeberNetwork_of_isLocalMin`, `unifacility_cost_eq_norm_sum` |
| Section 6, item 1 (Steiner point of triangle & Example 2.1) | `steinerPointComplex`, `steinerPointPlanar_spec`, `steinerPointComplex_example_three_terminals`, `steinerPointComplex_example_three_terminals_ne_printed_denom` |
| Section 6, item 2 (balanced $6$th-root knapsack) | `IsBalancedSixthRootTuple`, `isBalancedSixthRootTuple_terminalRoot`, `sInf_balancedSixthRootTuple_le_steinerTreeLength` |

## Formalization Notes

During formalization of `arXiv:2102.03303v1` (`Steiner_length_US2021.tex`), seven minor typographical or algebraic discrepancies in the compiled preprint were observed. In each case, the Lean formalization establishes the mathematically intended result under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with a compiling counterexample witnessing the printed expression:

1. **Section 1, Eq. (1.1) (`Steiner_length_US2021.tex:73`, `arXiv:2102.03303v1`)**: The inter-facility double sum is printed with inner upper limit $\ell - 1$ ($\sum_{k=1}^{\ell} \sum_{r=k+1}^{\ell-1} \widetilde{m}_{rk} \lvert W_r W_k \rvert$), which omits every pair involving $W_\ell$ and makes the inter-facility sum empty when $\ell = 2$ (whereas Eq. (5.8) at line 531 includes $m \lvert W_1 W_2 \rvert$). `weberCost` uses $k < r < \ell$; `weberCostPrinted_lt_weberCost_two` and `weberCostPrinted_two_erratum_witness` (`WeberGeometry.lean`) verify the strict discrepancy for $\ell = 2$ with $n = 3$ distinct terminals and positive weights.
2. **Section 3, Corollary 3.3 (`Steiner_length_US2021.tex:334`, `arXiv:2102.03303v1`)**: The real-part membership for $6$th roots of unity $U_j \in \{\upsilon_0, \dots, \upsilon_5\}$ is printed as $\{U_{jx}\}_{j=1}^n \subset \{1, \pm 1/2\}$, omitting $-1 = \operatorname{Re}(\upsilon_3)$ (which occurs whenever a terminal direction is opposite to $\overrightarrow{\ell_1}$, including Examples 2.2, 4.1, and 4.2, as well as symmetric 4-terminal trees). `terminalRoot_re_mem` establishes membership in $\{1, -1, 1/2, -1/2\}$, and `terminalRoot_symmetricFourSteiner_re_notMem` (`SteinerLengthTheorem.lean`) witnesses `-1 ∉ {1, 1/2, -1/2}` on a genuine 4-terminal full Steiner tree.
3. **Section 4, Example 4.2 (`Steiner_length_US2021.tex:398, 401`, `arXiv:2102.03303v1`)**: Line 398 prints $\lvert (-15 - 8/\sqrt{3}) - \mathbf{i}(8 + 15\sqrt{3}) \rvert = 30 + 15/\sqrt{3} \approx 39.237604$, whereas the exact norm is $30 + 16/\sqrt{3} \approx 39.237604$ (and $30 + 15/\sqrt{3} \approx 38.660254 < 39$). Line 401 prints $S_3 = (2, -2\sqrt{3})$, which coincides with $P_1$, whereas Figure 5(a) and $120^\circ$ symmetry give $S_3 = (-2, 2\sqrt{3})$. `isFullSteinerTree_exSt6`, `exSt6_terminalRoots_and_length`, `exSt6_erratum_printed_length`, and `exSt6_erratum_printed_S3` (`SteinerExamples.lean`) verify both the true configuration/length and the printed discrepancies.
4. **Section 5, Example 5.2 (`Steiner_length_US2021.tex:626`, `arXiv:2102.03303v1`)**: The $y$-coordinate numerator of $W_2$ prints $7187445\sqrt{11}$ alongside $\approx 4.756175$, whereas the true radical is $7187445\sqrt{33}$ (giving $y \approx 4.756175$ and optimal cost $\approx 41.280608$). `exWeber4_pick_optimality_and_equilibrium` and `exWeber4_erratum_printedW2_not_optimal` (`WeberExamples.lean`) verify global optimality for $\sqrt{33}$ and strict suboptimality (`> 41.3`, non-equilibrium) for $\sqrt{11}$.
5. **Section 5, Example 5.3 (`Steiner_length_US2021.tex:736`, `arXiv:2102.03303v1`)**: The reduced 4-terminal 2-facility objective is printed as $\widetilde{m}_{1,3}\lvert Q_1 W_3\rvert + m_3\lvert P_3 W_2\rvert + m_4\lvert P_4 W_2\rvert + m_5\lvert P_5 W_3\rvert$, omitting the inter-facility term $+\widetilde{m}_{2,3}\lvert W_2 W_3\rvert$ (which is immediately included in Eq. (5.16) on lines 740–743). `ex5t3f_phantom_lower_bound` formalizes the intended coupled bifacility reduction, and `ex5t3f_erratum_printed_reduced_cost` (`WeberExamples.lean`) shows that without $+\widetilde{m}_{2,3}\lvert W_2 W_3\rvert$, $(W_2, W_3) = (P_3, P_5)$ gives a cost strictly below the optimal trifacility cost.
6. **Section 5, Example 5.3 (`Steiner_length_US2021.tex:773-774, 779`, `arXiv:2102.03303v1`)**: Lines 773–774 print $\cos \gamma_3 = \frac{m_4^2 + \widetilde{m}_{2,3}^2 - m_4^2}{2\widetilde{m}_{2,3}m_4}$ and $\cos \gamma_4 = \frac{m_3^2 + \widetilde{m}_{2,3}^2 - m_3^2}{2\widetilde{m}_{2,3}m_3}$ instead of subtracting $m_3^2$ and $m_4^2$ (true values $43/56$ and $53/64$ vs. printed $6/7$ and $3/4$). Line 779 omits the factors $z_1, z_2$ inside $\mathfrak{q}_1$, causing the printed expression to collapse identically to $1$ rather than the phantom point used at line 789. Both are verified in `ex5t3f_cost_trig_and_radicals` and `ex5t3f_errata_counterexamples` (`WeberExamples.lean`).
7. **Section 6, item 1 (`Steiner_length_US2021.tex:832`, `arXiv:2102.03303v1`)**: Rationalizing $\frac{454 + 250\sqrt{3} + \mathbf{i}(262 + 150\sqrt{3})}{112 + 60\sqrt{3}}$ yields denominator $(112^2 - 3 \cdot 60^2)/8 = 218$ (matching $\approx 4.108004 + 2.416637\,\mathbf{i}$), whereas line 832 prints denominator $1703$. `steinerPointComplex_example_three_terminals` and `steinerPointComplex_example_three_terminals_ne_printed_denom` (`PlanarFoundations.lean`) verify denominator `218` and inequality with `1703`.

## Verification

Verified on `HEAD` with zero `sorry`s and using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2102_03303
```
