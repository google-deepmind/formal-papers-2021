# `arXiv:2112.04341v1` — Dark Discrete Breather Modes in Monoaxial Chiral Helimagnet with Easy-Plane Anisotropy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper:

> I. G. Bostrem, E. G. Ekomasov, J. Kishine, A. S. Ovchinnikov, V. E. Sinitsyn,
> *"Dark discrete breather modes in monoaxial chiral helimagnet with easy-plane anisotropy"*,
> `arXiv:2112.04341v1` (2021); published in *Physical Review B* **104**, 214420 (2021).

## Source & Attribution

- **Title**: *Dark discrete breather modes in monoaxial chiral helimagnet with easy-plane anisotropy*
- **Author(s)**: I. G. Bostrem, E. G. Ekomasov, J. Kishine, A. S. Ovchinnikov, V. E. Sinitsyn
- **Copyright**: Copyright © 2021 I. G. Bostrem, E. G. Ekomasov, J. Kishine, A. S. Ovchinnikov, V. E. Sinitsyn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.04341 (`arXiv:2112.04341v1`); DOI: https://doi.org/10.1103/PhysRevB.104.214420; arXiv cond-mat.mtrl-sci (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Mathematical scope**: Formalizes the discrete monoaxial chiral helimagnet Hamiltonian, raising-variable dynamics and coupled real amplitude reduction, linear spin-wave dispersion, forced-ferromagnetic ground-state energy optimality (`β > β_cr`), cubic Duffing reduction (Appendix A continuum limit and Figure 13 phase portraits), single and elliptic periodic bright/dark breather lattice families (`cn`, `nd`, `sn`) with their hyperbolic limits, four-regime parameter classification and Figs. 1–4 cutoffs, open-chain shooting recursion and boundary conditions, Floquet realification and monodromy stability theory (Eq. (24)), and six repaired source discrepancies logged in [Formalization Notes](#formalization-notes).
* **Clarifications on numerical simulations and approximations**:
  * Numerical lattice scans (`L = 101`, `2 × 10¹¹` trial runs, and plotted curves/spectra in Figs. 1–12) are descriptive physics visualizations; the formalization establishes the exact discrete residual, repaired shooting step (`shootingNext_solves_static`), Floquet monodromy matrix equivalence, exact `s₀ = 0` unit-circle stability for arbitrary `L`, and concrete `CrNb₃S₆` (`L = 3` / boundary) witnesses rather than reproducing floating-point ODE integrations.
  * In the edge first-integral relation at `DarkBreathers.tex:342`, `≈` reflects the truncation of higher-order `O(ψ⁴)` terms in the small-amplitude expansion; the printed `ψ²` constant coefficient `2 (1 + W) / W` versus the exact leading coefficient `((1 + W) / W)²` is documented as Item 6 in [Formalization Notes](#formalization-notes).

## Module Architecture

* [`Papers/arxiv_2112_04341.lean`](Papers/arxiv_2112_04341/) — Umbrella module importing all seven leaf modules below.
* [`SpinModel.lean`](Papers/arxiv_2112_04341/SpinModel.lean) — Physical/dimensionless couplings (`ChiralHelimagnetParams`), Hamiltonian (Eq. (1)), complex raising dynamics (Eq. (2)), real amplitude reduction (Eqs. (3)–(4)), linear spin-wave dispersion (Eq. (5)), dimensionless bond energy and forced-ferromagnetic ground-state minimality (`β > β_cr`), topological charge, linear momentum density, and `CrNb₃S₆` witness.
* [`Duffing.lean`](Papers/arxiv_2112_04341/Duffing.lean) — Cubic Duffing ODE (Eq. (6)), conserved first integral (Eq. (22)), single bright (`sech`, Eq. (13)) and single dark (`tanh`, Eq. (16)) breather solutions, smallness criteria, and spatial asymptotics.
* [`BrightLattices.lean`](Papers/arxiv_2112_04341/BrightLattices.lean) — Periodic type-1 (`cn`, Eqs. (8)–(10)) and type-2 (`nd`, Eq. (11)) bright breather lattices, periods, first integrals, exact ratio `ψ_min / ψ_max = dn(K, κ) = √(1 - κ²)`, and hyperbolic limits as `c → 0±`.
* [`DarkLattices.lean`](Papers/arxiv_2112_04341/DarkLattices.lean) — Periodic dark breather lattices (`sn`, Eqs. (14)–(15)), both period forms, peak-to-first-integral identity, sharp small-amplitude criterion (`β < α ∨ c < β / 2 - α`), hyperbolic kink limit as `c → (-α² / (2 β))⁻`, and nonexistence of global `c < 0` solutions.
* [`ClassificationAndBoundary.lean`](Papers/arxiv_2112_04341/ClassificationAndBoundary.lean) — Upper/lower Duffing coefficients (Eqs. (7), (17)), Appendix A continuum limits, Fig. 13 phase-portrait structure, four-regime classification and Figs. 1–4 cutoffs, repaired Eq. (18) shooting recursion (`shootingA`, `shootingNext`), top-dark and bottom-dark boundary analyses (Eqs. (19)–(20)), and edge derivative expansion (Eq. (23)).
* [`FloquetStability.lean`](Papers/arxiv_2112_04341/FloquetStability.lean) — Open-chain raising equations (`raisingRHS`, `raisingFlowVec`), realification (`realifySpin`/`complexifySpin`), exact `2L × 2L` Jacobian (`fluctuationMatrix`), half-period `T = π / ω` breather periodicity, monodromy operator (Eq. (24)) via `PaperLib.Analysis.ODE.Floquet`, complex multiplier equivalence, forced-ferromagnetic (`s₀ = 0`) unit-circle stability, and `L = 3` witnesses.
* [`Errata.lean`](Papers/arxiv_2112_04341/Errata.lean) — Standard-Lean-axiom disproofs and non-vacuity witnesses for the six algebraic discrepancies in `DarkBreathers.tex` (see [Formalization Notes](#formalization-notes)).

## Main Declarations Map

| Source Reference (`DarkBreathers.tex`) | Lean Declaration(s) | Summary |
| :--- | :--- | :--- |
| Sec. II, Eq. (1) | `ChiralHelimagnetParams`, `hamiltonian`, `energyPerBond` | 1D chiral helimagnet Hamiltonian & dimensionless couplings |
| Sec. II, Eqs. (2)–(4) | `IsRaisingMotion`, `IsAmplitudeSystem`, `isRaisingMotion_ansatz_iff` | Exact equivalence of complex raising EOM and real amplitude system |
| Sec. II, Eq. (5), line 117 | `swDispersion`, `swDispersionShifted`, `linearized_dispersion_of_plane_wave`, `static_amplitude_wavevector` | Spin-wave band `[Ω(0), Ω(π)]` and static spiral wavevector `k a = -δ` |
| Sec. II, Eqs. (6), (22) | `SolvesDuffing`, `duffingFirstIntegral`, `duffingFirstIntegral_const` | Duffing ODE and conserved first integral |
| Sec. II, Eqs. (13), (16) | `singleBrightBreather`, `singleDarkBreather`, `abs_singleBrightBreather_lt_one_iff`, `singleDarkBreather_asymptotic_lt_one_iff` | Single bright (`sech`) and dark (`tanh`) breathers and bounds |
| Sec. II, Eqs. (8)–(11) | `brightLatticeOne`, `brightLatticeTwo`, `abs_brightLatticeOne_lt_one_iff`, `tendsto_brightLatticeOne_nhdsGT_zero`, `tendsto_brightLatticeTwo_nhdsLT_zero` | Both periodic bright breather lattices and `c → 0±` limits |
| Sec. II, Eqs. (14)–(15), line 193 | `darkLattice`, `darkPeriod_eq_four_mul_K_sqrt`, `abs_darkLattice_lt_one_iff`, `tendsto_darkLattice_nhdsLT`, `duffingFirstIntegral_nonneg_of_solvesDuffing` | Periodic dark breather lattice, sharp amplitude cutoff, kink limit, `c < 0` blow-up |
| Sec. II & Appendix A, Eqs. (7), (17), Fig. 13 | `topCoeffs`, `botCoeffs`, `appendixA_top_limit`, `appendixA_bot_limit`, `duffing_phase_portrait_bright`, `duffing_phase_portrait_dark` | Band-edge Duffing reductions, `O(ε³)` limits, and phase-portrait structure |
| Sec. II–III, Figs. 1–4, `CrNb₃S₆` | `topBright_params_iff`, `topBright_cutoff_iff`, `topDark_params_iff`, `topDark_cutoff_iff`, `botBright_params_iff`, `botBright_cutoff_iff`, `botDark_params_iff`, `botDark_cutoff_iff`, `crNb3S6_only_dark_regimes`, `crNb3S6_botDark_exists` | Four-regime classification, frequency cutoffs, and `CrNb₃S₆` witness |
| Sec. III, Eqs. (18)–(20), (23), line 347 | `StaticEdgeLeft`, `BoundaryCond`, `shootingNext_solves_static`, `topDark_boundary_contradiction`, `exists_botDark_boundary`, `edgeFirstIntegral_coeff`, `brightLatticeTwo_min_div_max` | Repaired shooting step, edge compatibility, edge integral expansion, and `dn K = √(1 - κ²)` |
| Sec. IV, Eqs. (24)–(25), line 433 | `fluctuationMatrix`, `monodromyMatrix`, `fluctuation_floquet_representation`, `fluctuation_zero_multiplier_norm_eq_one`, `hamiltonian_groundState_le`, `topologicalCharge`, `linearMomentumDensity` | Floquet monodromy & forced-FM stability, energy minimality above `β_cr`, topological charge & momentum |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2112_04341
lake exe axioms --module Papers.arxiv_2112_04341
```

## Formalization Notes

This note records six localized algebraic or typographical discrepancies identified in the compiled LaTeX source `DarkBreathers.tex` (`arXiv:2112.04341v1`, *Dark discrete breather modes in monoaxial chiral helimagnet with easy-plane anisotropy*, by I. G. Bostrem, E. G. Ekomasov, J. Kishine, A. S. Ovchinnikov, and V. E. Sinitsyn). Each discrepancy is accompanied by a machine-checked counterexample theorem in [`Papers/arxiv_2112_04341/Errata.lean`](Papers/arxiv_2112_04341/Errata.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the corresponding sharp statement proved across the main formalization.

### Summary of Repaired Discrepancies

### 1. Lower Bound on First Integral `c` for Type-2 Bright Lattices (`DarkBreathers.tex:155`)

* **Printed text (`DarkBreathers.tex:155`)**: States that for the `nd` bright lattice solution (Eq. (11)) (`α > 0`, `β > 0`, `c < 0`), *"the `c`-values are bounded from below `c > -α²/(2β²)`."*
* **Sharp condition**: Inside Eqs. (11)–(12), the square-root arguments `α²/β² + 2c/β` and `α² + 2βc` are positive if and only if `c > -α² / (2 β)`, with a single power of `β` in the denominator.
* **Formal disproof & repair**:
  * Disproof: `Papers.arxiv_2112_04341.erratum_brightTwo_lower_bound` exhibits `(α, β, c) = (1, 1/2, -3/2)`, where `-α²/(2β²) = -2 < -3/2 < 0` yet `α²/β² + 2c/β = -2 < 0`.
  * Non-vacuity witness & sharp equivalence: `Papers.arxiv_2112_04341.erratum_brightTwo_lower_bound_nonvacuity` and `Papers.arxiv_2112_04341.brightTwo_radicand_pos_iff`; downstream `BrightLattices.lean` theorems use `-(α ^ 2 / (2 * β)) < c`.

### 2. First-Integral Interval `0 < c < β/2 - α` for Dark Breather Lattices (`DarkBreathers.tex:193`)

* **Printed text (`DarkBreathers.tex:193`)**: States that for the dark breather lattice (Eq. (14)) (`α < 0`, `β < 0`, `c > 0`), *"Condition on the parameter `c`, which is positive, repeats that of the bright modes (Eq. (10))"* (`0 < c < β / 2 - α`).
* **Sharp condition**: For `α < 0`, `β < 0`, and `0 < c < -α² / (2 β)`, the peak amplitude `√((α + √(α² + 2 β c)) / β)` of `darkLattice` is strictly less than `1` if and only if `β < α ∨ c < β / 2 - α`. In the small-amplitude dark regime `β < α` (and specifically when `β / 2 < α < 0`), `β / 2 - α` is negative, making `0 < c < β / 2 - α` empty while bounded `|darkLattice| < 1` solutions exist across `0 < c < -α² / (2 β)`.
* **Formal disproof & repair**:
  * Disproofs: `Papers.arxiv_2112_04341.erratum_dark_c_upper_bound_crNb3S6` (proving `0 < c < β / 2 - α` is empty for `crNb3S6Params` at `Ω = -7/25`) and `Papers.arxiv_2112_04341.erratum_dark_c_upper_bound` (refuting necessity under `|darkLattice| < 1`).
  * Non-vacuity & sharp equivalence: `Papers.arxiv_2112_04341.crNb3S6_botDark_exists` and `Papers.arxiv_2112_04341.abs_darkLattice_lt_one_iff`.

### 3. Shooting Recursion Eq. (18) Sign/Factor and Parenthesis Placement (`DarkBreathers.tex:251, 256`)

* **Printed text (`DarkBreathers.tex:251, 255-256`)**: Prints
  `s_{n+1} = (-A_n √((1 - s_n²)(1 + q₀²)) + √(1 + (1 - s_n²) q₀² - A_n²)) / (1 + (1 - s_n²) q₀²)`
  and `A_n = s_{n-1} √(1 - s_n²) √(1 + q₀²) + s_n (Ω - √(1 - s_{n-1}² + 2 B √(1 - s_n²)))`.
* **Sharp formulas**: Solving `StaticInterior` (Eq. (3) at `cos(ka + δ) = 1`) yields
  * `A_n = s_{n-1} √(1 - s_n²) √(1 + q₀²) + s_n (Ω - √(1 - s_{n-1}²) + 2 B √(1 - s_n²))` (closing parenthesis before `+ 2 B √(1 - s_n²)`), and
  * `s_{n+1} = (-A_n √((1 - s_n²)(1 + q₀²)) + s_n √(1 + (1 - s_n²) q₀² - A_n²)) / (1 + (1 - s_n²) q₀²)` (factor `s_n` multiplying the second square root so the discriminant `s_n² (1 + (1 - s_n²) q₀² - A_n²)` agrees with the signed branch across `s_n < 0`, `s_n = 0`, and `s_n > 0`).
* **Formal disproofs & repair**:
  * Disproofs: `Papers.arxiv_2112_04341.erratum_shootingA_misbracketed` (showing `shootingALiteral ≠ shootingA` and violation of `StaticInterior` at `crNb3S6Params, Ω = 1 - B √3, s_prev = 0, s_curr = 1/2`) and `Papers.arxiv_2112_04341.erratum_shooting_recursion_missing_factor` (showing both `shootingNextLiteral` and `shootingNextFixedALiteral` return `W⁻¹ ≠ 0` and violate `StaticInterior` at `(s_prev, s_curr) = (0, 0)`).
  * Repair & witness: `Papers.arxiv_2112_04341.shootingA`, `Papers.arxiv_2112_04341.shootingNext`, `Papers.arxiv_2112_04341.shootingNext_at_zero`, `Papers.arxiv_2112_04341.shootingNext_solves_static`, and `Papers.arxiv_2112_04341.shootingNext_solves_static_witness`.

### 4. Bottom-Dark Boundary Inequality Direction (`DarkBreathers.tex:307`)

* **Printed text (`DarkBreathers.tex:307`)**: From `Ω < 1 - B - √(1 + q₀²)` and `Ω ≈ √(1 - s_L²) (1 - 2 B - √(1 + q₀²))` (`DarkBreathers.tex:294-297`), deduces `√(1 - s_L²) < (B + √(1 + q₀²) - 1) / (2 B + √(1 + q₀²) - 1)`.
* **Sharp inequality**: Because `1 ≤ W = √(1 + q₀²)`, for any `B > 0` the factor `1 - 2 B - W` is strictly negative (`-(2 B + W - 1) < 0`). Dividing `Ω < -(B + W - 1)` by `-(2 B + W - 1)` reverses the inequality to `(B + W - 1) / (2 B + W - 1) < √(1 - s_L²) < 1`.
* **Formal disproof & repair**:
  * Disproof: `Papers.arxiv_2112_04341.erratum_botDark_boundary_inequality_direction` refutes the `<` direction using `crNb3S6Params` at `Ω = -7/25`.
  * Sharp bounds & constructive existence: `Papers.arxiv_2112_04341.botDark_boundary_bounds`, `Papers.arxiv_2112_04341.exists_botDark_boundary`, and `Papers.arxiv_2112_04341.botDark_boundary_crNb3S6`.

### 5. Elliptic Function Quarter-Period Value `dn(K, κ)` (`DarkBreathers.tex:347`)

* **Printed text (`DarkBreathers.tex:347`)**: Writes `ψ_min / ψ_max = dn K = 1 - κ²` when fitting the type-2 bright breather lattice (Eq. (11)).
* **Sharp identity**: `jacobiDn κ (legendreK κ) = √(1 - κ²)` for `κ² < 1`, missing the square root in `DarkBreathers.tex:347`. (Notably, the companion numerical estimate `κ² ≈ 0.994298` on lines 347–349 reflects `√(1 - κ²) ≈ 0.0755` rather than `1 - κ² ≈ 0.0057` for the plotted edge amplitude ratio.)
* **Formal disproofs & repair**:
  * Disproofs: `Papers.arxiv_2112_04341.erratum_dn_K_formula` (`κ = 1/2`) and `Papers.arxiv_2112_04341.erratum_brightTwo_min_div_max_formula` (`brightLatticeTwo` at `(2, 1, -1)`).
  * Exact identity: `Papers.arxiv_2112_04341.brightLatticeTwo_min_div_max`.

### 6. Edge First-Integral Expansion Constant Coefficient (`DarkBreathers.tex:342`)

* **Printed text (`DarkBreathers.tex:342`)**: Substituting Eq. (23) into Eq. (22) writes `c ≈ (α² + α (2 + √(1 + q₀²)) / √(1 + q₀²) + 2 (1 + √(1 + q₀²)) / √(1 + q₀²)) ψ²_{L/2}`.
* **Sharp formula**: While `≈` drops higher-order `O(ψ⁴)` terms, the exact `ψ²` constant term arising from `((1 + W - Ω - 2 B) / W)² - α` is `((1 + W) / W)²` rather than `2 (1 + W) / W`. The difference `((1 + W) / W)² - 2 (1 + W) / W = -q₀² / W²` vanishes if and only if the Dzyaloshinskii–Moriya ratio `q₀ = 0`, and strictly fails even in the leading `ψ → 0` `O(ψ²)` limit whenever `q₀ ≠ 0`.
* **Formal disproofs & repair**:
  * Disproofs: `Papers.arxiv_2112_04341.erratum_edgeFirstIntegral_const_coeff` (refuting `((1 + W) / W)² = 2 (1 + W) / W` via `crNb3S6Params`) and `Papers.arxiv_2112_04341.erratum_edgeFirstIntegral_asymptotic_coeff` (refuting the printed `ψ²` leading coefficient along `𝓝[≠] 0` via `crNb3S6Params`).
  * Exact expansion & equivalence: `Papers.arxiv_2112_04341.edgeFirstIntegral_coeff`, `Papers.arxiv_2112_04341.edgeFirstIntegral_const_coeff_eq_iff`, `Papers.arxiv_2112_04341.edgeFirstIntegral_const_coeff_diff`, and `Papers.arxiv_2112_04341.tendsto_edgeFirstIntegral_div_sq`.
