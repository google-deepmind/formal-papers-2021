# Shadow Wave Solutions for a Scalar Two-Flux Conservation Law with Rankine–Hugoniot Deficit

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tanja Krunić and Marko Nedeljkov, *"Shadow wave solutions for a scalar two-flux conservation law with Rankine-Hugoniot deficit"* (`arXiv:2105.14297v1`).

## Formalization Notes

The following five statement discrepancies were identified while formalizing Tanja Krunić and Marko Nedeljkov, *"Shadow wave solutions for a scalar two-flux conservation law with Rankine-Hugoniot deficit"* (`arXiv:2105.14297v1`, `KrunicNedeljkovShadowWaves.tex`). Each item is accompanied by a compiling counterexample on genuine smooth carriers in `Papers/arxiv_2105_14297/Counterexamples.lean` and an adjusted formulation in the main formalization.

### 1. Pointwise vs. Uniform Flux Separation (Section 1.1 Assumption 1 and Section 2.1 Theorem 2.1)

- **Source statement (`KrunicNedeljkovShadowWaves.tex`, lines 318–319, 416–445, 511)**: Assumption 1 requires pointwise dominance $f_l(u) > f_r(u)$ for all $u \in \Omega$, and the proof of Theorem 2.1 (line 511) deduces that $\kappa = f_l(u_0) - f_r(u_1) > 0$.
- **Note**: When the global minimum $\theta_l$ of $f_l$ and the global maximum $\theta_r$ of $f_r$ differ ($\theta_l \neq \theta_r$), pointwise dominance $f_l(u) > f_r(u)$ for all $u \in \mathbb{R}$ does not prevent $f_l(\theta_l) < f_r(\theta_r)$, so classical Rankine–Hugoniot pairs $f_l(u^-) = f_r(u^+)$ can exist and $\kappa = f_l(u_0) - f_r(u_1)$ can be strictly negative at overcompressible states $(u_0, u_1)$.
- **Counterexample (`Counterexamples.lean`)**: For the smooth whole-line convex-type flux $f_l(u) = e^{-u} + \sqrt{u^2 + 1}$ (`errata1LeftFlux`) and concave-type flux $f_r(u) = -e^{-u} - \sqrt{(u - 10)^2 + 1} + 5$ (`errata1RightFlux`), $f_r(u) < f_l(u)$ holds for all $u \in \mathbb{R}$ (`isPointwiseSeparatedFluxPair_errata1`), linear power asymptotics ($\nu_1 = \nu_2 = 1$, $\chi = -1$) hold, and strict overcompressibility $f_l'(1) > 0 > f_r'(11)$ holds at $(u_0, u_1) = (1, 11)$ (`strict_overcompressive_errata1`), yet $\kappa = f_l(1) - f_r(11) < 0$ (`rhDeficit_errata1_neg`), classical Rankine–Hugoniot pairs exist (`exists_isRankineHugoniotPair_errata1`), and no stationary `ShadowWaveNet` or four-state shadow profile solves the PDE on $\mathbb{R} \times (0, \infty)$ (`errata1_pointwiseSeparation_counterexample`).
- **Repair (`Defs.lean`, `Overcompressive.lean`)**: Defining uniform separation $f_r(\theta_r) < f_l(\theta_l)$ (`IsUniformlySeparatedFluxPair`) guarantees $\kappa = f_l(u_0) - f_r(u_1) > 0$ for every $(u_0, u_1) \in \mathbb{R}^2$ (`IsUniformlySeparatedFluxPair.rhDeficit_pos`).

### 2. Power-Growth Exponent Sign $\nu_1, \nu_2 \ge 0$ vs. Example 2.2 (Section 2.1 Theorem 2.1 and Example 2.2)

- **Source statement (`KrunicNedeljkovShadowWaves.tex`, lines 424, 645–654)**: Theorem 2.1 (line 424) restricts the asymptotic exponents in $f_l(u) \sim u^{\nu_1}$, $f_r(u) \sim \chi u^{\nu_2}$ ($u \to +\infty$) to $\nu_1, \nu_2 \ge 0$, and Example 2.2 (lines 645–654) applies Theorem 2.1 to $f_l(u) = \sqrt{u^2 + 1} + 1$, $f_r(u) = (u^2 + 1)^{-1/2}$ with $\chi = 1$.
- **Note**: Every whole-line concave-type flux $f_r$ satisfies $f_r(u) \le f_r(\theta_r)$ for all $u \in \mathbb{R}$ and therefore cannot satisfy $f_r(u) \sim u^{\nu_2}$ as $u \to +\infty$ for any $\nu_2 > 0$. In Example 2.2, $f_r(u) = (u^2 + 1)^{-1/2} \sim u^{-1}$ has exponent $\nu_2 = -1 < 0$.
- **Counterexample (`Counterexamples.lean`)**: `not_hasPowerGrowthAtTop_pos_of_isConcaveTypeFlux` rules out $\nu > 0$ for any concave-type flux, and `hasPowerGrowthAtTop_neg_one_example2RightFlux` / `not_hasPowerGrowthAtTop_nonneg_example2RightFlux` verify that `example2RightFlux` has exponent $\nu_2 = -1$ and fails `HasPowerGrowthAtTop` for every $\nu \ge 0$.
- **Repair (`Overcompressive.lean`)**: Theorem 2.1 is proved for arbitrary real exponents $\nu_1, \nu_2 \in \mathbb{R}$ satisfying $\min(\nu_1, \nu_2) < 1$ (when $\chi = 1$) or $\min(\nu_1, \nu_2) < 2$ (when $\chi = -1$) (`exists_stationary_shadowWave_full_classification`), which encompasses Example 2.2.

### 3. Asymptotic Prefactors and Unit-Exponent Boundary in Table 1 (Section 2.1 Theorem 2.1 and Table 1)

- **Source statement (`KrunicNedeljkovShadowWaves.tex`, lines 580, 587, 605, 609, 612–614)**: In Section 2.1:
  1. Row 6 ($\nu_1 = \nu_2 \in [1, 2)$, $\chi = -1$) prints $(1 + c_2 / c_1)^{1 / \nu_1}$ in the denominators of $\xi_0$ and $\xi_1$ (line 614), whereas the derivation in the proof (line 587) gives $1 + (c_2 / c_1)^{1 / \nu_1}$.
  2. Rows 4 and 5 list $\nu_1 = 1, \nu_2 \ge 1$ and $\nu_1 \ge 1, \nu_2 = 1$ as singular shock waves with asymmetric exponents $\alpha = 1, \beta = 1/\nu_2$ (respectively $\alpha = 1/\nu_1, \beta = 1$).
  3. Rows 1 and 4 print $\xi_1 + \xi_2 = \kappa$ in place of $\xi_0 + \xi_1 = \kappa$.
- **Note**:
  1. For $\nu_1 > 1$, $(1 + c_2 / c_1)^{1 / \nu_1} < 1 + (c_2 / c_1)^{1 / \nu_1}$, so the printed Table 1 row 6 formula yields $\xi_0 + \xi_1 > \kappa$ rather than $\xi_0 + \xi_1 = \kappa$.
  2. At the unit-exponent intersection $\nu_1 = \nu_2 = 1$, both exponents equal $\alpha = \beta = 1$ (so neither component is a minor component in the sense of Definition 1.3, and the limit is a delta shock wave rather than a singular shock wave), while evaluating the asymmetric row 4 formula at $\nu_1 = \nu_2 = 1$ yields $\xi_0 + \xi_1 = \kappa (1 + c_1 / c_2) \neq \kappa$.
- **Counterexample (`Counterexamples.lean`)**: `table1_equalExponent_denom_counterexample` demonstrates the denominator discrepancy at $\nu_1 = 3 / 2$, and `table1_unitExponent_boundary_counterexample` demonstrates the $\nu_1 = \nu_2 = 1$ boundary behavior.
- **Repair (`Overcompressive.lean`)**: `exists_deltaShockWave_of_eq_exponent_lt_two` uses the exact denominator $1 + (c_2 / c_1)^{1 / \nu_1}$ for all $\nu_1 = \nu_2 \in [1, 2)$, and `exists_singularShockWave_of_left_lt_right` / `exists_singularShockWave_of_right_lt_left` state the singular shock wave branch under strict inequality $1 \le \nu_1 < \nu_2 < 2$ (respectively $1 \le \nu_2 < \nu_1 < 2$).

### 4. Convexity/Monotonicity Condition for Pure Centered Rarefaction Fans (Section 2.2 and Table 2)

- **Source statement (`KrunicNedeljkovShadowWaves.tex`, lines 313, 717–759)**: Definition 1.1 defines convex-type and concave-type fluxes via unique local extrema without requiring $f_l'$ or $f_r'$ to be monotone on $[u_l, \theta_l]$ or $[u_r, \theta_r]$ (Remark 1.1, line 313). Section 2.2 and Table 2 state that whenever $u_r < \theta_r$ (respectively $u_l < \theta_l$), the outer wave connecting $\theta_r$ to $u_r$ (respectively $u_l$ to $\theta_l$) is a single centered rarefaction wave $\overrightarrow{R}(\theta_r, u_r)$ (respectively $\overleftarrow{R}(u_l, \theta_l)$).
- **Note**: When $f_r'$ fails to be antitone on $[u_r, \theta_r]$ (or $f_l'$ fails to be monotone on $[u_l, \theta_l]$), the characteristic speed $f_r'(u)$ is not monotone across $[u_r, \theta_r]$, so a pure centered rarefaction fan $\overrightarrow{R}(\theta_r, u_r)$ does not exist in general (compound rarefaction-shock waves appear instead).
- **Counterexample (`Counterexamples.lean`)**: For Example 2.1's smooth concave-type flux $f_r(u) = -(1 + 2u^2)/(1 + u^2)$ (`example1RightFlux`, with global maximum $\theta_r = 0$ and inflection point $u = -1/\sqrt{3}$) and right datum $u_r = -2 < 0$, no continuous self-similar profile $w(x/t)$ on the first quadrant with $\lim_{\xi \to 0^+} w(\xi) = 0$ and $\lim_{\xi \to +\infty} w(\xi) = -2$ solves the distributional conservation law (`errata4_subcase_ii_rarefaction_counterexample`).
- **Repair (`Rarefaction.lean`, `Riemann.lean`)**: Under `StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ θₗ) θₗ)` and `StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ θᵣ) θᵣ)`, centered rarefaction fans are constructed under $C^1$ regularity (`continuous_backwardRarefaction`, `continuous_forwardRarefaction`) and all four Table 2 subcases hold (`exists_riemann_shadow_rarefaction_solution`, `riemann_table2_subcase_i`–`iv`).

### 5. Affine Two-Flux Sign Parameter and Positive-Amplitude Condition (Section 2.3)

- **Source statement (`KrunicNedeljkovShadowWaves.tex`, lines 784–804)**: For affine fluxes $f_l(u) = p_l u + q_l$ and $f_r(u) = p_r u + q_r$ with $p_l \ge 0$ and $p_r \le 0$, Section 2.3 invokes Table 1 with $\chi = 1$, $\nu_1 = \nu_2 \in [1, 2)$ and states the affine delta-shock formula ($u(x, t) \approx U + (p_l u_0 - p_r u_1 + q_l - q_r) t \delta(x)$) for arbitrary states $(u_0, u_1)$.
- **Note**: First, for $p_r < 0$, $f_r(u) = p_r u + q_r \sim -|p_r| u^1$ as $u \to +\infty$ has asymptotic sign $\chi = -1$ rather than $\chi = 1$. Second, a positive-amplitude stationary delta shock wave (`ShadowWaveNet` with $u_{0,\varepsilon}, u_{1,\varepsilon} > 0$ as $\varepsilon \to 0^+$) exists only when $\kappa = p_l u_0 - p_r u_1 + q_l - q_r > 0$; when $\kappa < 0$, the required amplitudes $\xi_0, \xi_1$ are negative.
- **Repair (`LinearBridge.lean`)**: `affine_twoFlux_deltaShockWave` constructs the positive-amplitude stationary delta shock `ShadowWaveNet` for all $p_l > 0$, $p_r < 0$, and $\kappa > 0$, while `affine_twoFlux_centered_solution` establishes the Section 2.3 delta-shock limit unconditionally for all $p_l \ge 0$, $p_r \le 0$, and $q_l, q_r, u_0, u_1 \in \mathbb{R}$ using signed $O(\varepsilon^{-1})$ intermediate states $u_0 + \xi_0 / \varepsilon$ and $u_1 + \xi_1 / \varepsilon$.

## Source & Attribution

- **Title**: *Shadow wave solutions for a scalar two-flux conservation law with Rankine-Hugoniot deficit*
- **Author(s)**: Tanja Krunić, Marko Nedeljkov
- **Copyright**: Copyright © 2021 Tanja Krunić, Marko Nedeljkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.14297 (`arXiv:2105.14297v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All Lean declarations in `Papers/arxiv_2105_14297/*.lean` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- Every mathematical definition, assumption, theorem, classification table, worked example, and analytical-numerical verification formula in the compiled source (`KrunicNedeljkovShadowWaves.tex`, lines 1–1070) is formalized:
  - **Section 1 & Section 1.1**: two-flux conservation law $\partial_t u + \partial_x (H(x) f_r(u) + (1 - H(x)) f_l(u)) = 0$ on $\mathbb{R} \times (0, \infty)$, Rankine–Hugoniot deficit $\kappa = f_l(u_0) - f_r(u_1)$, convex-type and concave-type fluxes (Definition 1.1), Figure 1 model flux pairs, Assumption 1, $\varepsilon \to 0^+$ power-scaling asymptotics, ray-supported Dirac distributions in $\mathcal{D}'(\omega, \mathbb{R})$, shadow wave nets (Definition 1.2), and delta vs. singular shock waves (Definition 1.3).
  - **Section 2.1**: exact distributional integration-by-parts identities on the upper half-plane, unconditional mass convergence and weak uniqueness of stationary shadow waves, Theorem 2.1 existence and Table 1 asymptotic classification across all subquadratic exponent regimes, and Examples 2.1–2.2.
  - **Section 2.2**: unique admissible interface states $(u_0, u_1) = (\max(u_l, \theta_l), \max(u_r, \theta_r))$, centered backward and forward rarefaction waves $\overleftarrow{R}(u_l, \theta_l)$ and $\overrightarrow{R}(\theta_r, u_r)$ under $C^1$ regularity via a Legendre-type derivative identity, general Riemann composite shadow-rarefaction existence and distributional limit, all four subcases (i)–(iv) of Table 2, and a smooth joint witness realizing every subcase.
  - **Section 2.3**: classical Rankine–Hugoniot impossibility for affine fluxes $f_l(u) = p_l u + q_l$, $f_r(u) = p_r u + q_r$ ($p_l > 0 > p_r$), centered delta-shock solutions, and Example 2.3.
  - **Section 2.4**: $2 \times 2$ augmented system `(u, h)`, Roe linearization conditions, diagonalization and spectral splitting, Godunov finite-volume update, closed-form discrete evolution $u_0^n = 1 + 3 n \Delta t / \Delta x$ and $u_j^n = 1$ ($j \neq 0$), Krejić–Krunić–Nedeljkov discrete singular surface sum $\sum_{j=-M}^M (u_j^n - 1)\,\Delta x = 3 n \Delta t$, and exact cross-section agreement with Example 2.1. (Floating-point mesh visualizations in Figures 5–6 are not rendered.)
- Five minor statement discrepancies in `arXiv:2105.14297v1` are documented with compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2105_14297/Defs.lean` | Spacetime domains, two-flux, convex/concave-type fluxes, ray Dirac distributions, shadow wave nets, delta/singular shock predicates |
| `Papers/arxiv_2105_14297/Overcompressive.lean` | Distributional PDE identities, weak uniqueness, Theorem 2.1, Table 1, Examples 2.1–2.2 |
| `Papers/arxiv_2105_14297/Rarefaction.lean` | Effective interface states $(u_0, u_1)$, admissibility uniqueness, centered backward/forward rarefactions, $C^1$ Legendre derivative identities |
| `Papers/arxiv_2105_14297/Riemann.lean` | Composite shadow-rarefaction nets, general Riemann existence, Table 2 subcases (i)–(iv), joint non-vacuity witness |
| `Papers/arxiv_2105_14297/RoeGodunov.lean` | $2 \times 2$ Roe linearization, spectral splitting, Godunov scheme, closed-form spike evolution, discrete singular surface sum |
| `Papers/arxiv_2105_14297/LinearBridge.lean` | Affine/linear two-flux conservation law (Section 2.3, Example 2.3) and analytical-numerical bridge to Section 2.1 |
| `Papers/arxiv_2105_14297/Counterexamples.lean` | Compiling counterexamples on genuine carriers for the five source notes in `## Formalization Notes` |

## Source Correspondence

| Source Location (`KrunicNedeljkovShadowWaves.tex`) | Lean Declarations (`namespace Papers.arxiv_2105_14297`) |
|:--- |:--- |
| Sec. 1 Eqs. (1)–(6), Fig. 1 | `twoFlux`, `riemannInitial`, `IsRankineHugoniotPair`, `IsOvercompressive`, `rhDeficit`, `fig1CaseA*`–`fig1CaseD*` (`Defs.lean`) |
| Sec. 1.1 Def. 1.1, Assumption 1 | `IsConvexTypeFluxOn`, `IsConcaveTypeFluxOn`, `IsConvexTypeFlux`, `IsConcaveTypeFlux`, `convexFluxMin`, `concaveFluxMax`, `IsPointwiseSeparatedFluxPair`, `IsUniformlySeparatedFluxPair` (`Defs.lean`) |
| Sec. 1.1 Defs. 1.2–1.3 | `shadowProfile`, `shadowStrength`, `ShadowWaveNet`, `IsMajorExponent`, `IsMinorExponent`, `ShadowWaveNet.HasDeltaLimit`, `ShadowWaveNet.IsDeltaShockWave`, `ShadowWaveNet.IsSingularShockWave` (`Defs.lean`) |
| Sec. 1.1 lines 371–374 (weak uniqueness) | `tendsto_strength_of_stationary_shadowWave_solution`, `hasDeltaLimit_of_stationary_shadowWave_solution`, `weak_unique_stationary_shadowWave` (`Overcompressive.lean`) |
| Sec. 2.1 Thm. 2.1, Table 1 | `exists_deltaShockWave_of_min_lt_one`, `exists_deltaShockWave_of_eq_exponent_lt_two`, `exists_singularShockWave_of_left_lt_right`, `exists_singularShockWave_of_right_lt_left`, `exists_stationary_shadowWave_full_classification` (`Overcompressive.lean`) |
| Sec. 2.1 Ex. 2.1, Ex. 2.2 | `example1LeftFlux`, `example1RightFlux`, `example1_deltaShockWave`, `example2LeftFlux`, `example2RightFlux`, `example2_deltaShockWave` (`Overcompressive.lean`) |
| Sec. 2.2, Fig. 3, Table 2 | `effectiveLeftState`, `effectiveRightState`, `unique_admissible_intermediate_states_iff`, `backwardRarefaction`, `forwardRarefaction` (`Rarefaction.lean`); `riemannCompositeNet`, `exists_riemann_shadow_rarefaction_solution`, `riemann_table2_subcase_i`–`iv`, `riemannWitness_satisfies_all_subcases` (`Riemann.lean`) |
| Sec. 2.3, Ex. 2.3 | `affineFlux`, `not_exists_classical_rh_connection_affine`, `affine_twoFlux_centered_solution`, `affine_twoFlux_deltaShockWave`, `example23_linear_deltaShockWave` (`LinearBridge.lean`) |
| Sec. 2.4 Roe–Godunov system and update | `IsRoeLinearization`, `godunovStep`, `godunovIter`, `isRoeLinearization_roeMatrix`, `godunovIter_roeInitialGrid_eq`, `discreteSingularSurface`, `sum_Icc_godunovIter_roeInitialGrid_singular_excess` (`RoeGodunov.lean`); `tendsto_example1_strength_eq_discreteSingularSurface` (`LinearBridge.lean`) |
