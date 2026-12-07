# Formalization of `arXiv:2111.15001v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three compiled statements in F. Bakharev, A. Enin, Yu. Petrova, and N. Rastegaev, *Impact of dissipation ratio on vanishing viscosity solutions of the Riemann problem for chemical flooding model* (`arXiv:2111.15001v1`) whose literal formulations admit counterexamples under the paper's standing assumptions `(F1)`–`(F4)`, `(A1)`–`(A3)`, and `A > 0`. In each case, the main conclusions of the paper (Theorem 1 and Theorem 2) remain valid unchanged, and the formalization provides both a verified counterexample to the literal statement and a proof of the sharpened statement used in the proof chain.

### 1. Proposition 2 C (`04-Dyn-system.tex`, lines 327–332)

- **Compiled claim**: For every velocity $v > 0$, any trajectory starting in the open domain $\Omega = (0, 1) \times (c^+, c^-)$ either exits $\Omega$ through $\{s = 0\}$ as $\xi$ increases or converges to an equilibrium on $\{c = c^+\}$ as $\xi \to +\infty$ (and symmetrically cannot exit through $\{s = 1\}$ as $\xi$ increases).
- **Counterexample**: In the `Type 0` regime $0 < v < 1 / (1 + d_1)$, on the upper boundary $s = 1$ the flux satisfies $f(1, c) = 1 > v(1 + d_1)$, so $s' = (f(s, c) - v(s + d_1)) / A(s, c) > 0$ along $\{s = 1\}$. Trajectories initialized in $\Omega$ sufficiently close to $\{s = 1\}$ exit $\Omega$ through $\{s = 1\}$ in finite forward time $\xi_0 > 0$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2111_15001.prop1_C_counterexample_type0` in [`TrajectoryProperties.lean`](Papers/arxiv_2111_15001/TrajectoryProperties.lean).
- **Formalization**: Add the hypothesis $1 / (1 + d_1) \le v$ (equivalently $s' \le 0$ along $\{s = 1\}$), which holds in all non-`Type 0` portraits (`Type 0-I` through `Type IV`) and suffices for every downstream use. Proved in `Papers.arxiv_2111_15001.prop1_C_forward` and `prop1_C_orbitS_forward` in [`TrajectoryProperties.lean`](Papers/arxiv_2111_15001/TrajectoryProperties.lean).

### 2. Proposition 3 A (`04-Dyn-system.tex`, lines 346–350)

- **Compiled claim**: Whenever $u^-_1(v) \ne u^-_2(v)$ (i.e., $s_1(c^-, v) < s_2(c^-, v)$), there exists a unique half-trajectory inside $\Omega$ converging to $u^-_2(v) = (s_2(c^-, v), c^-)$ as $\xi \to -\infty$.
- **Counterexample**: At the borderline `Type 0-I` velocity $v = 1 / (1 + d_1)$, we have $s_1(c^-, v) < s_2(c^-, v) = 1$ (so $u^-_1(v) \ne u^-_2(v)$), yet the top boundary $\{s = 1\}$ is invariant under the planar ODE and coincides with the unique unstable manifold leaving $u^-_2(v) = (1, c^-)$. Consequently, no trajectory in the open domain $\Omega$ converges to $u^-_2(v)$ as $\xi \to -\infty$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2111_15001.prop2_A_counterexample_type0_I` in [`SaddleCharts.lean`](Papers/arxiv_2111_15001/SaddleCharts.lean).
- **Formalization**: Require the strict lower bound $1 / (1 + d_1) < v < v_{\tan}(c^-)$ so that $u^-_2(v)$ lies in $(0, 1) \times \{c^-\}$. Proved in `Papers.arxiv_2111_15001.prop2_A` in [`SaddleCharts.lean`](Papers/arxiv_2111_15001/SaddleCharts.lean).

### 3. Lemma 8 (`05-Proof.tex`, lines 279–285)

- **Compiled claim**: Whenever the phase portrait at $v = v_{\max}$ is of `Type II-IV` (i.e., $v_{\max} = \min(v_{\tan}(c^+), v_{\tan}(c^-))$), the boundary limit satisfies $\kappa_{\mathrm{crit}} = \lim_{v \to v_{\max}^-} \kappa(v) > 0$, a saddle connection at $v_{\max}$ exists for every $\kappa \in (0, \kappa_{\mathrm{crit}}]$, and $v(\kappa) = v_{\max}$ on $(0, \kappa_{\mathrm{crit}}]$.
- **Counterexample**: When $v_{\max} = v_{\tan}(c^+) = v_{\tan}(c^-)$ **and** $s_1(c^+, v_{\max}) = s_2(c^-, v_{\max})$, the portrait at $v_{\max}$ is `Type II-IV`, yet the saturation gap collapses to zero. By Lemma 7 (`lemma7_tendsto_zero_of_sLower_eq_sUpper`), this forces $\kappa_{\mathrm{crit}} = 0$, no saddle connection exists at $v_{\max}$ for any $\kappa > 0$, and $v(\kappa) < v_{\max}$ with $s^+(\kappa) < s^-(\kappa)$ for all $\kappa > 0$. This degeneracy occurs on the paper's own motivating symmetric boomerang model (`boomerangFlux`, $\mu(c) = 1 + 4c(1 - c)$, with `modelAdsorption` $a(c) = 2c - c^2/2$ and `constOneCapillary` $A \equiv 1$), which satisfies all standing assumptions `(F1)`–`(F4)`, `(A1)`–`(A3)`, and $A > 0$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2111_15001.lemma8_erratum_boomerang_typeII_IV_counterexample` in [`MainTheorems.lean`](Papers/arxiv_2111_15001/MainTheorems.lean) (building on `boomerangFlux_lax_degeneracy` in [`RiemannAndBoomerang.lean`](Papers/arxiv_2111_15001/RiemannAndBoomerang.lean) and `lemma7_tendsto_zero_of_sLower_eq_sUpper` in [`BoundaryLimits.lean`](Papers/arxiv_2111_15001/BoundaryLimits.lean)).
- **Formalization**: Replace the portrait-type condition with the exact non-degeneracy condition $s_1(c^+, v_{\max}) < s_2(c^-, v_{\max})$ (which automatically implies $v_{\max} = \min(v_{\tan}(c^+), v_{\tan}(c^-))$ and covers all three non-degenerate tangency subcases: $v_{\max} < v_{\tan}(c^+)$, $v_{\max} < v_{\tan}(c^-)$, and $v_{\max} = v_{\tan}(c^+) = v_{\tan}(c^-)$ with $s_{\tan}(c^+) < s_{\tan}(c^-)$). Proved in `Papers.arxiv_2111_15001.lemma8_vMax_nondegenerate` in [`BoundaryLimits.lean`](Papers/arxiv_2111_15001/BoundaryLimits.lean), and jointly witnessed on `asymBoomerangFlux` in `theorem1_asymBoomerang_witness` in [`MainTheorems.lean`](Papers/arxiv_2111_15001/MainTheorems.lean). With Lemma 7 covering $s_1(c^+, v_{\max}) = s_2(c^-, v_{\max})$ and amended Lemma 8 covering $s_1(c^+, v_{\max}) < s_2(c^-, v_{\max})$, Theorem 1 holds unconditionally for all data satisfying `(F1)`–`(F4)`, `(A1)`–`(A3)`, and $A > 0$.

## Source & Attribution

- **Title**: *Impact of dissipation ratio on vanishing viscosity solutions of the Riemann problem for chemical flooding model*
- **Author(s)**: F. Bakharev, A. Enin, Yu. Petrova, N. Rastegaev
- **Copyright**: Copyright © 2021 F. Bakharev, A. Enin, Yu. Petrova, N. Rastegaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.15001 (`arXiv:2111.15001v1`); DOI: https://doi.org/10.1142/S0219891623500121; J. Hyperbolic Differ. Equ., 20(2):407-432, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers the mathematical definitions, lemmas, propositions, theorems, and boomerang flux analysis of `arXiv:2111.15001v1` for both dissipative regularizations of the two-phase chemical flooding conservation law system:

1. **Capillary pressure + non-equilibrium adsorption** (`SystemKind.nonEq`), with dissipation ratio $\kappa = \varepsilon_r / \varepsilon_c > 0$.
2. **Capillary pressure + polymer diffusion** (`SystemKind.diff`), with dissipation ratio $\kappa = \varepsilon_d / \varepsilon_c > 0$.

Every theorem in `Papers.arxiv_2111_15001` is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external postulates. All declarations live inside `namespace Papers.arxiv_2111_15001` and are re-exported from [`Papers/arxiv_2111_15001.lean`](Papers/arxiv_2111_15001/).

Section 6 (`09-generalisations.tex`) of the preprint contains informal discussion of possible future generalizations (relaxing `(F2)`–`(F4)`, three-parameter dissipation limits, and open stability questions) with no numbered claims; numerical plots and schematic phase-portrait figures are not formalized as numerical simulations, while all mathematical claims illustrated by those figures are proved analytically. Three compiled statements in `arXiv:2111.15001v1` (Proposition 2 C, Proposition 3 A, and Lemma 8) require sharper boundary hypotheses as documented in `## Formalization Notes`, where both counterexamples under the paper's standing assumptions and adjusted formulations are formally verified.

## Module Structure

| Module | Contents & Source Correspondence |
| --- | --- |
| [`ProblemStatement.lean`](Papers/arxiv_2111_15001/ProblemStatement.lean) | Standing assumptions `(F1)`–`(F4)`, `(A1)`–`(A3)`, `A > 0`; Definitions 1–5 (`IsRankineHugoniot`, `IsShockWave`, `IsCShock`, `IsSWave`, `IsRiemannTripleCompatible`, `IsAdmissibleCShockNonEq`, `IsAdmissibleCShockDiff`); PDE-to-ODE traveling-wave reductions (`travelingWave_pde_to_ode_nonEq`, `travelingWave_pde_to_ode_diff`); vanishing-viscosity convergence (`tendsto_vanishingViscosity_of_travelingWave`); Remark 1 (`remark1_velocity_admissibility`). |
| [`SmoothExtension.lean`](Papers/arxiv_2111_15001/SmoothExtension.lean) | Smooth compactly supported extensions of `f`, `a`, and `A` from `[0, 1]²` / `[0, 1]` to `ℝ²` / `ℝ` for global Lipschitz ODE flows. |
| [`NullclinesAndPortraits.lean`](Papers/arxiv_2111_15001/NullclinesAndPortraits.lean) | Ray-slope unimodality (`raySlope_unimodal`), nullcline branches `sLower` and `sUpper`, `vMin`, `cStar`, `vMax`, phase-portrait classification (`PortraitType`, `classifyPortrait_spec`), and Remark 6 (`remark_bad_portraits`). |
| [`RiemannAndBoomerang.lean`](Papers/arxiv_2111_15001/RiemannAndBoomerang.lean) | Proposition 1 (`prop_solution_RP`, `prop_solution_RP_general_c`); mobility-parametrized Buckley–Leverett fluxes (`mobilityFlux`, `fractionalFlowAssumptions_mobilityFlux`); symmetric boomerang model (`boomerangFlux`, `boomerangFlux_lax_degeneracy`, `boomerangFlux_lax_unique_cShock`); asymmetric boomerang witness (`asymBoomerangFlux`, `asymBoomerangFlux_nondegenerate_typeII_IV`); concrete adsorption/capillary witnesses (`modelAdsorption`, `constOneCapillary`, `joint_nonvacuity_witnesses`). |
| [`GlobalFlow.lean`](Papers/arxiv_2111_15001/GlobalFlow.lean) | Unified planar ODE system (`SystemKind`, `systemField`, `extVectorField`), global flow `traj` via `ODE.boundedLipschitzFlow`, and joint continuity in `(κ, v, p₀, ξ)`. |
| [`TrajectoryFlow.lean`](Papers/arxiv_2111_15001/TrajectoryFlow.lean) | Monotonicity and limits of the concentration coordinate `c(ξ)`, inverse time map `cTimeScaled`, and boundary invariance of `{s = 1}` when `v = 1 / (1 + d₁)`. |
| [`OrbitAndSlope.lean`](Papers/arxiv_2111_15001/OrbitAndSlope.lean) | Graph representation `orbitS` of trajectories over `(c⁺, c⁻)`, ODE slope `sSlope`, Proposition 2 E (`prop1_E`), and Remark 7 (`remark_difference_between_systems`). |
| [`TrajectoryProperties.lean`](Papers/arxiv_2111_15001/TrajectoryProperties.lean) | Linearization and eigenvalues at boundary critical points (Remark 4, `critical_points_eigenvalues`); Proposition 2 A (`prop1_A`); amended Proposition 2 C (`prop1_C_forward`, `prop1_C_backward`); and the `Type 0` counterexample (`prop1_C_counterexample_type0`). |
| [`ConnectingOrbits.lean`](Papers/arxiv_2111_15001/ConnectingOrbits.lean) | `IsConnectingOrbit`, `HasSaddleConnection`, equivalence with traveling-wave ODEs (`exists_isConnectingOrbit_iff_isTravelingWaveODE`), Lemma 1 (`lemma1_type0_typeIV_no_saddle_pair`, `lemma1_typeI_no_connection`, `lemma1_typeIII_no_connection`), borderline `Type I-II` and `Type II-III` non-existence (`typeI_II_no_connection`, `typeII_III_no_connection`), and Proposition 3 D (`prop2_D`). |
| [`SaddleCharts.lean`](Papers/arxiv_2111_15001/SaddleCharts.lean) | Local Lyapunov–Perron stable/unstable manifolds at `u⁻₂(v)` and `u⁺₁(v)` via `TauCeti.Analysis.ODE.LyapunovPerron.VectorField`; globalized separatrices `sUnstable` and `sStable`; amended Proposition 3 A (`prop2_A`), Proposition 3 B (`prop2_B`), matching equivalence (`hasSaddleConnection_iff_sStable_eq_sUnstable`), and the `Type 0-I` counterexample (`prop2_A_counterexample_type0_I`). |
| [`SlopeBarriers.lean`](Papers/arxiv_2111_15001/SlopeBarriers.lean) | Small-`κ` and large-`κ` slope comparison barriers for Type II shooting and uniqueness of `v` for fixed `κ` (`lemma4_unique_v_of_hasSaddleConnection`). |
| [`SeparatrixProperties.lean`](Papers/arxiv_2111_15001/SeparatrixProperties.lean) | Continuous parameter dependence of `sStable` and `sUnstable` and Proposition 3 C local monotonicity (`prop2_C_sStable_strictMono_param`, `prop2_C_sUnstable_strictAnti_param`). |
| [`ShootingAndMonotonicity.lean`](Papers/arxiv_2111_15001/ShootingAndMonotonicity.lean) | Lemma 2 (`lemma2_exists_kappa`), Lemma 3 (`lemma3_unique_kappa`), canonical shooting map `kappaOfV`, Lemma 4 (`lemma4_strictAntiOn_kappaOfV`), and Lemma 5 (`lemma5_continuousOn_kappaOfV`). |
| [`BoundaryLimits.lean`](Papers/arxiv_2111_15001/BoundaryLimits.lean) | Critical threshold `kappaCrit`, Lemma 6 (`lemma6_kappa_tendsto_atTop_at_vMin`), Lemma 7 (`lemma7_tendsto_zero_of_sLower_eq_sUpper`), amended Lemma 8 (`lemma8_vMax_nondegenerate`), and inversion on `(κ_crit, ∞)` (`exists_unique_v_of_kappa_gt_kappaCrit`). |
| [`MainTheorems.lean`](Papers/arxiv_2111_15001/MainTheorems.lean) | Theorem 2 (`theorem2_typeII`); inverse wave-speed and shock-state curves (`vOfKappa`, `sMinusOfKappa`, `sPlusOfKappa`); Theorem 1 (`theorem1_system`, `theorem1_nonEq`, `theorem1_diff`); symmetric boomerang counterexample to unguarded Lemma 8 (`lemma8_erratum_boomerang_typeII_IV_counterexample`); and non-degenerate `Type II-IV` witness (`theorem1_asymBoomerang_witness`). |

## Main Results

- **Proposition 1 (`prop_solution_RP`, `prop_solution_RP_general_c`)**: constructs the speed-compatible three-wave Riemann decomposition $(1, 1) \to^s (s^-, 1) \to^{c\text{-shock}} (s^+, 0) \to^s (0, 0)$ for every $v \in [1/(1 + d_1), \min(v_{\tan}(0), v_{\tan}(1))]$.
- **Theorem 2 (`theorem2_typeII`)**: for arbitrary boundary concentrations $0 \le c^+ < c_* < c^- \le 1$, establishes existence, uniqueness, strict antitonicity, and continuity of $\kappa(v) > 0$ on $(v_{\min}, v_{\max})$, with $\kappa(v) \to +\infty$ as $v \to v_{\min}^+$ and $\kappa(v) \to \kappa_{\mathrm{crit}}^+$ as $v \to v_{\max}^-$.
- **Theorem 1 (`theorem1_system`, `theorem1_nonEq`, `theorem1_diff`)**: for both the capillary non-equilibrium adsorption and capillary-diffusion systems, proves that for every $\kappa \in (0, \infty)$ there exists a unique admissible, speed-compatible Riemann solution with $c$-shock speed $v(\kappa) \in (v_{\min}, v_{\max}]$; moreover $v$ is non-increasing and continuous on $(0, \infty)$, strictly decreasing on $(\kappa_{\mathrm{crit}}, \infty)$, with $v(\kappa) \to v_{\min}$ as $\kappa \to +\infty$ and $v(\kappa) \to v_{\max}$ as $\kappa \to 0^+$.
- **Model Witnesses (`joint_nonvacuity_witnesses`, `boomerangFlux_lax_degeneracy`, `lemma8_erratum_boomerang_typeII_IV_counterexample`, `theorem1_asymBoomerang_witness`)**: verify all standing hypotheses jointly on explicit Buckley–Leverett boomerang fluxes, concave adsorption $a(c) = 2c - c^2/2$, and $A(s, c) = 1$, contrasting the degenerate $\kappa_{\mathrm{crit}} = 0$ symmetric boomerang case against the non-degenerate $\kappa_{\mathrm{crit}} > 0$ asymmetric boomerang case.

## Verification

Build and check the entire paper under standard Lean axioms with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2111_15001
```
