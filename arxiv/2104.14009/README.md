# Formalization of `arXiv:2104.14009v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Akiko Fukuda, Etsuo Segawa, and Sennosuke Watanabe, *A variant of the discrete Burgers equation derived from the correlated random walk and its ultradiscretization* (`arXiv:2104.14009v2`).

## Source & Attribution

- **Title**: *A variant of the discrete Burgers equation derived from the correlated random walk and its ultradiscretization*
- **Author(s)**: Akiko Fukuda, Etsuo Segawa, Sennosuke Watanabe
- **Copyright**: Copyright © 2021 Akiko Fukuda, Etsuo Segawa, Sennosuke Watanabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.14009 (`arXiv:2104.14009v2`); arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Complete coverage of compiled results**: Every mathematical definition, algebraic derivation, ultradiscretization limit, numbered theorem (`Theorem 1`, `Theorem 2`, `Corollary 3`, `Theorem 4`), the 32-row Table 1 classification, and the Section 5.2 fundamental-diagram analysis in `main.tex` (`arXiv:2104.14009v2`) is formalized in `namespace Papers.arxiv_2104_14009`.
- **Repaired source notes**: Four local discrepancies in `v2` `main.tex` (the intermediate coefficient at `main.tex:184`, missing individual nonnegativity in Theorem 1 `\eqref{a1}` at `main.tex:369-381`, the strict inequality `0 < \tilde{V}_j^n` at `main.tex:561`, and the Case (iii) jam-velocity substitution at `main.tex:758`) are formally analyzed with explicit counterexamples and sharp repaired statements; see [Formalization Notes](#formalization-notes).
- **Fundamental diagram & dynamical convergence assumption (`main.tex:725-785`)**: In `arXiv:2104.14009v2`, the authors derive the trapezoidal fundamental diagram under the assumption that after sufficient discrete time evolution the dynamics settle into one of three flow regimes (`main.tex:731, 784-785`), leaving the proof of dynamical convergence to future work. We prove the unconditional trapezoidal upper envelope `q ≤ min(ρ, 1 - ρ, \tilde{V}_{\min} / (2L))` for all Cesàro time-average limits (`tendsto_trafficCesaroFlow_le_trapezoidal`, `tendsto_trafficCesaroFlow_le_trapezoidal_vMin`) and formalize the full two-phase algebraic derivation and piecewise equivalence (`trapezoidalFundamentalDiagram_eq_piecewise`, `fundamentalDiagram_of_twoPhase_regimes`).
- **Empirical plots**: Figures 1--5 (`main.tex:655-717`) are numerical simulations (`N = 30` space-time diagrams and `N = 50` fundamental-diagram plots at `n = 100`) and carry no additional theorem obligation.

## Module Structure

| Module | Paper sections | Key declarations |
|---|---|---|
| `Papers.arxiv_2104_14009.DiscreteCRW` | §§1--2 | `IsDiscreteDiffusion`, `discreteColeHopf`, `IsDiscreteBurgers`, `isDiscreteBurgers_discreteColeHopf`, `IsCorrelatedRandomWalk`, `IsCRWDiscreteDiffusion`, `isCRWDiscreteDiffusion_of_crw`, `crwColeHopfU`, `crwColeHopfV`, `IsCRWDiscreteBurgers`, `isCRWDiscreteBurgers_of_crwDiscreteDiffusion`, `crw_intermediate_coeff_erratum`, `exists_nonconstant_pos_crw` |
| `Papers.arxiv_2104_14009.Ultradiscretization` | §3, §1 & §4 Rule 184 | `tendsto_ultradiscrete_max2`, `tendsto_ultradiscrete_max3`, `crwDiffParam`, `tendsto_crwDiffusion_ultradiscrete`, `IsCRWUltradiscreteDiffusion`, `IsCRWUltradiscreteDiffusionWithBot`, `crwUltradiscreteColeHopfU`, `crwUltradiscreteColeHopfV`, `IsCRWUltradiscreteBurgersWithR`, `isCRWUltradiscreteBurgersWithR_of_coleHopf`, `crwBurgersParam`, `tendsto_crwBurgers_ultradiscrete`, `eventually_ud_gburgers_eq_ud_burgers`, `rule184_eq_ultradiscreteBurgers` |
| `Papers.arxiv_2104_14009.CellularAutomata` | §4 | `crwBurgersFlux`, `IsCRWBurgersNormalized`, `isCRWBurgersNormalized_of_withR`, `isCRWBurgersNormalized_iff_flux`, `crwBurgersInitialInv`, `crwBurgers_v_eq_sub_flux`, `crwBurgersCA` (via `Dynamics.twoSidedCA 2`), `isCRWBurgersNormalized_traj`, `crwBurgersNormalized_unique`, `theorem_CA_literal_false`, `theorem_CA`, `theorem_I`, `corollary_CA_box`, `corollary_CA_int`, `corollary_CA_fuzzy` |
| `Papers.arxiv_2104_14009.TrafficFlow` | §5 | `theorem_CQ`, `theorem_CQ_time_invariant`, `crwBurgersFlux_eq_standard_of_le`, `crwBurgersFluxWithTop_top`, `crwBurgers_v_eq_v0_sub_flux`, `crwBurgers_v_bounds_of_vNeg1_zero`, `crwBurgers_flux_succ_eq_sub_prev`, `crwBurgers_vNeg1_zero_strict_pos_false`, `crwBurgers_two_step_flux_le`, `table1_verification`, `trafficDensity`, `trafficFlow`, `trafficCesaroFlow`, `trafficVMin`, `trafficCesaroFlow_le_bottleneck`, `trapezoidalFundamentalDiagram_corners`, `tendsto_trafficCesaroFlow_le_trapezoidal_vMin`, `twoPhaseDensity`, `twoPhaseFlow`, `twoPhaseFlow_caseI`, `twoPhaseFlow_caseII`, `twoPhaseFlow_caseIII_literal_false`, `twoPhaseFlow_caseIII_repaired`, `piecewiseFundamentalDiagram`, `trapezoidalFundamentalDiagram_eq_piecewise`, `fundamentalDiagram_of_twoPhase_regimes` |
| `Papers.arxiv_2104_14009` | Umbrella | Public re-export of all four modules above |

## Statement Correspondence

| Paper label (`main.tex`) | Lean declaration (`Papers.arxiv_2104_14009.*`) | Status |
|---|---|---|
| `\eqref{d_heat}`, `\eqref{d_ch}`, `\eqref{d_burgers}` (§1) | `isDiscreteBurgers_discreteColeHopf` | Proved |
| `\eqref{crw0}`, `\eqref{eq:mu_R}`, `\eqref{crw3}` (§2) | `crw_right_elimination_eq`, `isCRWDiscreteDiffusion_of_crw`, `isCRWDiscreteDiffusion_half_iff` | Proved (+ `main.tex:184` note) |
| `\eqref{d_gch}`, `\eqref{d_gburgers}` (§2) | `isCRWDiscreteBurgers_of_crwDiscreteDiffusion`, `isCRWDiscreteBurgers_half_fst_iff` | Proved |
| `\eqref{ud_gheat}`, `\eqref{ud_gch}`, `\eqref{ud_gburgers}` (§3) | `tendsto_crwDiffusion_ultradiscrete`, `isCRWUltradiscreteBurgersWithR_of_coleHopf`, `tendsto_crwBurgers_ultradiscrete` | Proved |
| `R = -∞` & Rule 184 (§1, §3, §4) | `isCRWUltradiscreteDiffusionWithBot_bot_iff`, `eventually_ud_gburgers_eq_ud_burgers`, `rule184_eq_ultradiscreteBurgers` | Proved |
| `\eqref{udpb1}`, `\eqref{udpb2}` (§4) | `isCRWBurgersNormalized_of_withR`, `isCRWBurgersNormalized_iff_flux`, `crwBurgersCA`, `isCRWBurgersNormalized_traj` | Proved |
| Theorem 1 (``) | `theorem_CA_literal_false`, `theorem_CA_needs_vNeg1_nonneg`, `theorem_CA_needs_vZero_nonneg`, `theorem_CA` | Disproved literally; sharp repair proved |
| Theorem 2 (``) | `theorem_I` | Proved |
| Corollary 3 (``) & fuzzy CA | `corollary_CA_box`, `corollary_CA_int`, `corollary_CA_fuzzy` | Proved |
| Theorem 4 (``) | `theorem_CQ`, `theorem_CQ_time_invariant` | Proved |
| Simple RW reduction (`\tilde{V}_j^n = +∞`) & `\tilde{V}_j^{-1} = 0` regime (§5.1) | `crwBurgersFlux_eq_standard_of_le`, `crwBurgersFluxWithTop_top`, `crwBurgers_v_eq_v0_sub_flux`, `crwBurgers_v_bounds_of_vNeg1_zero`, `crwBurgers_flux_succ_eq_sub_prev`, `crwBurgers_vNeg1_zero_strict_pos_false` | Proved (+ `main.tex:561` note) |
| Table 1 (``, 32 rows / Cases I--VI) | `table1_verification` | Proved |
| Density `\rho`, flow `Q^n`, & trapezoidal envelope (§5.2) | `trafficDensity_const_in_time`, `trafficCesaroFlow_le_bottleneck`, `tendsto_trafficCesaroFlow_le_trapezoidal`, `tendsto_trafficCesaroFlow_le_trapezoidal_vMin` | Proved |
| Two-phase fundamental diagram & piecewise formula (`\eqref{Q0}`, `\eqref{rho_J}`, `\eqref{V_J}`, §5.2) | `twoPhaseFlow_caseI`, `twoPhaseFlow_caseII`, `twoPhaseDensity_caseII_mem_Icc_iff`, `twoPhaseFlow_caseIII_literal_false`, `twoPhaseFlow_caseIII_repaired`, `trapezoidalFundamentalDiagram_corners`, `trapezoidalFundamentalDiagram_eq_piecewise`, `fundamentalDiagram_of_twoPhase_regimes` | Proved (+ `main.tex:758` note) |

## Formalization Notes

This section records discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2104.14009v2`) of Akiko Fukuda, Etsuo Segawa, and Sennosuke Watanabe, *A variant of the discrete Burgers equation derived from the correlated random walk and its ultradiscretization*, together with formal counterexamples and sharp repairs proved under standard Lean axioms in `Papers/arxiv_2104_14009/`.

### 1. Intermediate elimination coefficient in Section 2 (`main.tex:184`)

- **Compiled text (`main.tex:184`, `arXiv:2104.14009v2`)**: When clearing the denominator `1 - p` from `\eqref{eq:mu_R}` (`main.tex:176-179`), the unnumbered display on line 184 prints
  $$f_{j+1}^{n+2} = p f_j^{n+1} + p f_{j+2}^{n+1} + \{p(1-p)^2 - p^2\} f_{j+1}^n.$$
- **Discrepancy**: Multiplying `\eqref{eq:mu_R}` by `1 - p` yields the coefficient `(1 - p)^2 - p^2 = -(2p - 1)` on `f_{j+1}^n`, not `p(1 - p)^2 - p^2`. The immediately following numbered recurrence `\eqref{crw3}` (`main.tex:188`) carries the exact coefficient `-(2p - 1)`.
- **Formalization**:
  - Counterexample at `p = 1/3`: `Papers.arxiv_2104_14009.crw_intermediate_coeff_erratum`.
  - Exact identity and full derivation of `\eqref{crw3}`: `Papers.arxiv_2104_14009.crw_correct_coeff` and `Papers.arxiv_2104_14009.isCRWDiscreteDiffusion_of_crw`.

### 2. Missing individual nonnegativity hypotheses in Theorem 1 (`main.tex:369-381`)

- **Compiled text (`main.tex:369-381`, `arXiv:2104.14009v2`, Theorem 1, ``)**: Assumes only
  $$0 \le U_j^0 \le L, \quad 0 \le \tilde{V}_j^{-1} + \tilde{V}_j^0 \le L \tag{a1}$$
  and concludes that `0 ≤ U_j^n ≤ L` and `0 ≤ \tilde{V}_j^n ≤ L` for all `n ≥ 1`.
- **Discrepancy**: Without individual nonnegativity `0 ≤ \tilde{V}_j^{-1}` and `0 ≤ \tilde{V}_j^0`, the induction base case at `n = 0` fails, and `\eqref{eq:thm1}` can fail even for `L = 1` under periodic boundary conditions with `N = 2`. Specifically, taking `U^0 = (1, 0)`, `\tilde{V}^{-1} = (0, -2)`, and `\tilde{V}^0 = (0, 2)` (period 2) satisfies `\eqref{a1}` everywhere, yet at `n = 1` we obtain `U_0^1 = 3 > 1`, `U_1^1 = -2 < 0`, `\tilde{V}_0^1 = 2 > 1`, and `\tilde{V}_1^1 = -2 < 0`. Furthermore, neither `0 ≤ \tilde{V}_j^{-1}` nor `0 ≤ \tilde{V}_j^0` can be dropped individually. (Theorem 2 at `main.tex:483` explicitly includes both `0 ≤ \tilde{V}_j^{-1}` and `0 ≤ \tilde{V}_j^0`.)
- **Formalization**:
  - Simultaneous counterexample to all four bounds: `Papers.arxiv_2104_14009.theorem_CA_literal_false`.
  - Sharpness counterexamples for each individual nonnegativity condition: `Papers.arxiv_2104_14009.theorem_CA_needs_vNeg1_nonneg` and `Papers.arxiv_2104_14009.theorem_CA_needs_vZero_nonneg`.
  - Sharp repaired Theorem 1 (adding `0 ≤ \tilde{V}_j^{-1}` and `0 ≤ \tilde{V}_j^0`): `Papers.arxiv_2104_14009.theorem_CA`. All downstream results in Sections 4 and 5 hold under this repair.

### 3. Strict positivity typo in the `\tilde{V}_j^{-1} = 0` regime (`main.tex:561`)

- **Compiled text (`main.tex:560-561`, `arXiv:2104.14009v2`, Section 5.1)**: Under `\tilde{V}_j^{-1} = 0`, states `I_j^0 = \tilde{V}_j^0` and writes "Namely, for all discrete time `n ≥ 1`, `0 < \tilde{V}_j^n ≤ \tilde{V}_j^0` holds in Theorem `\ref{thm_I}`."
- **Discrepancy**: Theorem 2 (``, `main.tex:487`) gives the non-strict lower bound `0 ≤ \tilde{V}_j^n`. Even when `\tilde{V}_j^0 = 1 > 0` for all `j` (`L = 1`, `N = 2`, `U^0 = (1, 0)`, `\tilde{V}^{-1} = 0`), a car moves into site 1 at `n = 1`, yielding `X_1^1 = 1` and `\tilde{V}_1^1 = \tilde{V}_1^0 - X_1^1 = 0`.
- **Formalization**:
  - Counterexample with strictly positive `\tilde{V}_j^0`: `Papers.arxiv_2104_14009.crwBurgers_vNeg1_zero_strict_pos_false`.
  - Sharp non-strict bound `0 ≤ \tilde{V}_j^n ≤ \tilde{V}_j^0`: `Papers.arxiv_2104_14009.crwBurgers_v_bounds_of_vNeg1_zero`.

### 4. Mixed-phase jam velocity substitution in Case (iii) (`main.tex:756-759`)

- **Compiled text (`main.tex:756-759`, `arXiv:2104.14009v2`, Section 5.2)**: For a pure jam flow section (`x = 1`, `\rho = \rho_J`), writes
  $$Q = \rho_J v_J = \rho_J \frac{\tilde{V}_{\min}}{2L - \tilde{V}_{\min}} = 1 - \rho_J = 1 - \rho.$$
- **Discrepancy**: The constant velocity `\tilde{V}_{\min} / (2L - \tilde{V}_{\min})` comes from `\eqref{V_J}` in the mixed-phase regime (ii) where `\rho_J = (2L - \tilde{V}_{\min}) / (2L)`. For general `\rho_J` in the pure jam branch `[1 - \tilde{V}_{\min} / (2L), 1]` (e.g. `L = 2`, `\tilde{V}_{\min} = 1`, `\rho_J = 1`), `\rho_J (\tilde{V}_{\min} / (2L - \tilde{V}_{\min})) = 1 / 3 ≠ 0 = 1 - \rho_J`. Equality holds if and only if `\rho_J = (2L - \tilde{V}_{\min}) / (2L)`; along the pure jam branch (`0 < \rho_J`), the flow `Q = 1 - \rho_J = 1 - \rho` corresponds to the density-dependent jam velocity `v_J(\rho_J) = (1 - \rho_J) / \rho_J`.
- **Formalization**:
  - Counterexample at `L = 2`, `\tilde{V}_{\min} = 1`, `\rho_J = 1` and exact equality locus: `Papers.arxiv_2104_14009.twoPhaseFlow_caseIII_literal_false` and `Papers.arxiv_2104_14009.twoPhaseFlow_caseIII_eq_iff`.
  - Sharp repaired Case (iii) identity and full piecewise equivalence: `Papers.arxiv_2104_14009.twoPhaseFlow_caseIII_repaired`, `Papers.arxiv_2104_14009.trapezoidalFundamentalDiagram_eq_piecewise`, and `Papers.arxiv_2104_14009.fundamentalDiagram_of_twoPhase_regimes`.
