# Effect of Nonlocal Transformations on the Linearizability and Exact Solvability of the Nonlinear Generalized Modified Emden Type Equations (`arXiv:2109.12059v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Omar Mustafa, *"Effect of nonlocal transformations on the linearizability and exact solvability of the nonlinear generalized modified Emden type equations"* (`arXiv:2109.12059v1`, published in *Int. J. Geom. Meth. Mod. Phys.* 19, 2022, 2250158).

## Formalization Notes

The notes below record three formula discrepancies, the critical-damping boundary behavior at $\eta = \pm 1$, and minor typographical observations in the compiled source `GMEE-PDM.tex` of Omar Mustafa, *"Effect of nonlocal transformations on the linearizability and exact solvability of the nonlinear generalized modified Emden type equations"* (`arXiv:2109.12059v1`), together with their repaired expressions and compiling counterexamples in [`Linearization.lean`](Papers/arxiv_2109_12059/Linearization.lean).

### 1. Parameter Identification for `GMEE1` in Section 2.1 (`GMEE-PDM.tex:154`)

- **Compiled statement**: Immediately after Eq. (11),
  $$\ddot{q}_{\pm} + (3\alpha q_{\pm} \pm 2\zeta)\dot{q}_{\pm} + \Omega^2 q_{\pm} \pm 2\zeta\alpha q_{\pm}^2 + \alpha^2 q_{\pm}^3 = 0, \qquad \Omega^2 = \zeta^2 + \omega^2,$$
  line 154 states: *"This dynamical equation is the GMEE (9) with $\gamma_0(\zeta) = -\zeta^2$ and $\gamma_1(\zeta) = 0$."*
- **Note**: Substituting $\gamma_0(\zeta) = -\zeta^2$ and $\gamma_1(\zeta) = 0$ into Eq. (9) yields $\ddot{q} + 3\alpha q\dot{q} + (\omega^2 - \zeta^2)q + \alpha^2 q^3 = 0$, which is Eq. (27) (`MEE1`). Eq. (11) (`GMEE1`) instead arises from $\gamma_0(\zeta) = \zeta^2$ and $\gamma_1(\zeta) = 2\zeta$, matching the summary in Section 1 (`GMEE-PDM.tex:136`).
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2109_12059.erratum_gmee1_param_identification_counterexample` in [`Linearization.lean`](Papers/arxiv_2109_12059/Linearization.lean) exhibits $s = \alpha = \omega = \zeta = 1$ and $q(t) = 1$ where the two residuals disagree.
  - Repaired derivation: `Papers.arxiv_2109_12059.eulerLagrange_rayleighHO_eq_gmeeHOResidual` in [`Linearization.lean`](Papers/arxiv_2109_12059/Linearization.lean) uses $\gamma_0(\zeta) = \zeta^2$ and $\gamma_1(\zeta) = 2\zeta$.

### 2. Missing Factor of $q_{\pm}$ in the Rayleigh Dissipation Function `R1` (`GMEE-PDM.tex:161-163`)

- **Compiled statement**: Eq. (13) prints
  $$\mathcal{R}_{\pm}(q_{\pm}, \dot{q}_{\pm}) = \frac{1}{2}(3\alpha q_{\pm} \pm 2\zeta)\dot{q}_{\pm}^2 + (\zeta^2 \pm 2\zeta\alpha q_{\pm}^2)\dot{q}_{\pm}.$$
- **Note**: In the general Rayleigh function in Eq. (6), the linear-in-velocity coefficient is $[\gamma_0(\zeta)q \pm \gamma_1(\zeta)\alpha q^2]\dot{q}$. In Eq. (13), the factor $q_{\pm}$ is omitted from $\zeta^2 q_{\pm}\dot{q}_{\pm}$, so $\partial \mathcal{R}_{\pm}/\partial \dot{q}_{\pm}$ contributes a constant $+\zeta^2$ instead of $+\zeta^2 q_{\pm}$ to the Euler–Lagrange equation in Eq. (15).
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2109_12059.erratum_rayleighHO_printed_counterexample` in [`Linearization.lean`](Papers/arxiv_2109_12059/Linearization.lean) shows that for $s = \alpha = \omega = \zeta = 1$ and $q(t) = 0$, `GMEE1` vanishes (`gmeeHOResidual = 0`) whereas the Euler–Lagrange expression with the printed formula (`rayleighHOPaper`) evaluates to $1 \neq 0$.
  - Repaired derivation: `Papers.arxiv_2109_12059.eulerLagrange_rayleighHO_eq_gmeeHOResidual` derives `GMEE1` from the corrected Rayleigh function `rayleighHO` containing $\zeta^2 q_{\pm}\dot{q}_{\pm}$.

### 3. Missing Factor of $q_{+}$ in the Rayleigh Dissipation Function `R2` (`GMEE-PDM.tex:263-266`)

- **Compiled statement**: Eq. (22) prints
  $$\mathcal{R}_{+}(q_{+}, \dot{q}_{+}) = \frac{1}{2}(3\alpha q_{+}(t) + 4\zeta)\dot{q}_{+}(t)^2 + (3\zeta^2 + 4\zeta\alpha q_{+}(t)^2)\dot{q}_{+}(t).$$
- **Note**: Comparing with Eq. (6) at $\gamma_0(\zeta) = 3\zeta^2$ and $\gamma_1(\zeta) = 4\zeta$, the factor $q_{+}(t)$ is omitted from $3\zeta^2 q_{+}(t)\dot{q}_{+}(t)$, so $\partial \mathcal{R}_{+}/\partial \dot{q}_{+}$ contributes $+3\zeta^2$ instead of $+3\zeta^2 q_{+}(t)$ to Eq. (21) (`GMEE2`).
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2109_12059.erratum_rayleighDHOPlus_printed_counterexample` in [`Linearization.lean`](Papers/arxiv_2109_12059/Linearization.lean) shows that for $\alpha = \omega = \zeta = 1$ and $q(t) = 0$, `GMEE2` vanishes (`gmeeDHOResidual = 0`) whereas the Euler–Lagrange expression with the printed formula (`rayleighDHOPlusPaper`) evaluates to $3 \neq 0$.
  - Repaired derivation: `Papers.arxiv_2109_12059.eulerLagrange_rayleighDHOPlus_eq_gmeeDHOResidual` derives `GMEE2` from the corrected Rayleigh function `rayleighDHOPlus` containing $3\zeta^2 q_{+}\dot{q}_{+}$.

### 4. Critical-Damping Boundary Behavior in Eqs. (30), (32), and (36)

- **Unified DHO solution at $\eta = \pm 1$**: In Section 4 (`GMEE-PDM.tex:408`), the unified damped/anti-damped harmonic oscillator formula in Eqs. (32) and (36),
  $$U_{\pm}(t) = \bigl[A\cosh(\beta t) + B\beta\sinh(\beta t)\bigr] e^{\mp\omega\eta t}, \qquad \beta = \omega\sqrt{\eta^2 - 1},$$
  is described as allowing arbitrary initial conditions $(U(0), \dot{U}(0))$ across $\eta < 1$, $\eta = 1$, and $\eta > 1$. While `dhoUnifiedSol` is a valid real solution of Eq. (19) and Eq. (35) for all $\eta \in \mathbb{R}$ (`Papers.arxiv_2109_12059.dhoUnifiedSol_solves_dhoPlus`, `Papers.arxiv_2109_12059.dhoUnifiedSol_solves_dhoSigned`), at critical damping $\eta = 1$ (and symmetrically $\eta = -1$) we have $\beta = 0$, so the $B\beta\sinh(\beta t)$ term vanishes identically. This leaves only the one-parameter family $A e^{-s\omega t}$ (`Papers.arxiv_2109_12059.dhoUnifiedSol_critical`) satisfying $\dot{U}(0) = -s\omega\eta U(0)$ (`Papers.arxiv_2109_12059.dhoUnifiedSol_critical_deriv_eq`) and omits the linearly independent secular mode $t e^{-s\omega t}$. Consequently, no choice of $(A, B)$ matches arbitrary $(U(0), \dot{U}(0))$ at $\eta = 1$ (`Papers.arxiv_2109_12059.erratum_dhoUnifiedSol_critical_initial_values_counterexample`), and `Papers.arxiv_2109_12059.dhoUnifiedSol_initial_values` in [`UnifiedDHO.lean`](Papers/arxiv_2109_12059/UnifiedDHO.lean) requires the boundary guards $\eta \neq 1$ and $\eta \neq -1$.
- **Hyperbolic `MEE1` solution at $\eta^2 = 1$**: Similarly, the hyperbolic form of Eq. (30) contains the quotient $A / \beta$ multiplying $\sinh(\beta t)$, which has a $0/0$ removable singularity at $\beta = 0$ ($\eta^2 = 1$). Accordingly, `Papers.arxiv_2109_12059.meeHypSol_solves_mee` in [`MEESolutions.lean`](Papers/arxiv_2109_12059/MEESolutions.lean) requires $\eta^2 \neq 1$.

### Minor Typographical Notes

- In Eq. (16) (`GMEE-PDM.tex:194`), `e-^{i\omega t}` is a LaTeX brace-placement typo for $e^{-i\omega t}$.
- In Section 3 (`GMEE-PDM.tex:332`), the prose cross-reference to Eq. (21) refers to Eq. (27) (`MEE1`).
- In Section 3 (`GMEE-PDM.tex:366`), the prose writes $B \le A$ where the Figure 4 caption (`GMEE-PDM.tex:309-310`) specifies $A \le B$ (panel (e) has $A = 0.7 > B = 0.2$ and panel (f) has $B = 0.7 > A = 0.2$).

## Source & Attribution

- **Title**: *Effect of nonlocal transformations on the linearizability and exact solvability of the nonlinear generalized modified Emden type equations*
- **Author(s)**: Omar Mustafa
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2109.12059 (`arXiv:2109.12059v1`); DOI: https://doi.org/10.1142/S0219887822501584; Int. J. Geom. Meth. Mod. Phys. 19 (2022) 2250158
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, nonlocal linearization identities, variational Euler–Lagrange plus Rayleigh derivations, exact closed-form solutions for the generalized modified Emden equations (`GMEE1`, `GMEE2`, `MEE1`) and linear oscillators (`HO-eq`, `DHO-eq`, `DHO1-eq`), real-valuedness across under-damped (`η < 1`), critically damped (`η = 1`), and over-damped (`η > 1`) regimes, initial-value solvability away from the critical-damping boundary (`η ≠ ±1`, where `β = 0` causes Eqs. (32) and (36) to collapse to a one-parameter family omitting the secular mode `t exp(-s ω t)`; similarly `meeHypSol_solves_mee` requires `η^2 ≠ 1` due to `A / β` in Eq. (30)), and position-dependent mass (PDM) reduction in `arXiv:2109.12059v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical trajectory plots in Figures 1–5 are illustrative visualizations and are outside the scope of symbolic theorem proving. Three minor formula discrepancies and the critical-damping boundary behavior at `η = ±1` in `arXiv:2109.12059v1` are documented with compiling counterexamples and amended forms in `## Formalization Notes`.

## Module Map

- [`Defs.lean`](Papers/arxiv_2109_12059/Defs.lean): differential equation residuals (`gmeeResidual`, `gmeeParamResidual`, `gmeeHOResidual`, `gmeeDHOResidual`, `meeResidual`, `dhoResidual`, `hoResidual`, `dhoPlusResidual`, `dhoSignedResidual`, and complex variants), quartic Duffing potential and Lagrangian (`duffingPotential`, `duffingLagrangian`), Rayleigh dissipation functions (`rayleighGeneral`, `rayleighHO`, `rayleighDHOPlus`, `rayleighMEE`), nonlocal transformation (`nonlocalTransform`), exact solutions (`gmeeHOSolComplex`, `gmeeHOSol`, `hoSol`, `gmeeDHOSolComplex`, `gmeeDHOSol`, `dhoPlusSol`, `meeSolComplex`, `meeTrigSolComplex`, `meeHypSol`, `dhoMinusSol`, `dhoUnifiedSol`), and PDM coordinate map (`pdmCoordMap`).
- [`Linearization.lean`](Papers/arxiv_2109_12059/Linearization.lean): special-case collapses of `GMEE0` (`gmeeResidual_zero_a1`, `gmeeResidual_zero_k`, `gmeeResidual_zero_a1_zero_k`), logarithmic-derivative rules and bidirectional equivalences (`deriv_nonlocalTransform_div`, `deriv_nonlocalTransform_linear_div`, `nonlocalTransform_iff_logDeriv_eq`, `nonlocalTransform_linear_iff_logDeriv_eq`), master second-order nonlocal linearization identity and equivalences (`dhoResidual_nonlocalTransform_eq_zero_iff`, `hoResidual_nonlocalTransform_eq_zero_iff`, `dhoPlusResidual_nonlocalTransform_gmeeDHO_eq_zero_iff`, `dhoPlusResidual_nonlocalTransform_mee_eq_zero_iff`), Euler–Lagrange plus Rayleigh derivations (`eulerLagrange_rayleighGeneral_eq_gmeeParamResidual`, `eulerLagrange_rayleighHO_eq_gmeeHOResidual`, `eulerLagrange_rayleighDHOPlus_eq_gmeeDHOResidual`, `eulerLagrange_rayleighMEE_eq_meeResidual`), and counterexamples to the three source discrepancies.
- [`GMEESolutions.lean`](Papers/arxiv_2109_12059/GMEESolutions.lean): Section 2 complex and real exact solutions for `GMEE1` → `HO-eq` and `GMEE2` → `DHO-eq`, global real-valuedness (`gmeeDHOSolComplexMod_im_eq_zero`, `dhoPlusSolComplex_im_eq_zero`), and nonlocal exponential-integral transformations (`hasDerivAt_gmeeHOAntideriv`, `nonlocalTransform_gmeeHOSol_eq_hoSol`, `hasDerivAt_gmeeDHOAntideriv`, `nonlocalTransform_gmeeDHOSol_eq_dhoPlusSol`).
- [`MEESolutions.lean`](Papers/arxiv_2109_12059/MEESolutions.lean): Section 3 complex and real exact solutions for `MEE1` → `DHO-eq` (`meeSolComplex_solves_meeComplex`, `meeHypSol_solves_mee`), parameter reparameterizations (`meeSolComplex_spec_eq_meeTrigSolComplex`, `meeTrigSolComplex_eq_meeHypSolComplex`), global real-valuedness (`meeHypSolComplex_im_eq_zero`, `dhoMinusSolComplex_im_eq_zero`), nonlocal transformation (`hasDerivAt_meeAntideriv`, `nonlocalTransform_meeHypSol_eq_dhoMinusSol`), and the Chandrasekar et al. (2012) special case (`meeTrigSol_chandrasekar2012_special_case`).
- [`UnifiedDHO.lean`](Papers/arxiv_2109_12059/UnifiedDHO.lean): Section 4 parameter absorption (`dhoPlusSol_eq_dhoUnifiedSol`, `dhoMinusSol_eq_dhoUnifiedSol`), real regime specializations (`dhoUnifiedSol_underdamped`, `dhoUnifiedSol_critical`, `dhoUnifiedSol_overdamped`), damped/anti-damped ODE verification (`dhoUnifiedSol_solves_dhoSigned`, `dhoUnifiedSol_solves_dhoPlus`), initial-value solvability (`dhoUnifiedSol_initial_values`) and critical-damping boundary obstruction (`dhoUnifiedSol_critical_deriv_eq`, `erratum_dhoUnifiedSol_critical_initial_values_counterexample`), and PDM reduction to a mixed-type Liénard equation (`gmeeResidual_pdmCoordMap`, `gmeeResidual_pdmCoordMap_eq_zero`).
