# Blow-up and lifespan estimates for a damped wave equation in the Einstein–de Sitter spacetime with nonlinearity of derivative type

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2102.01137v2** (DOI: `10.1007/s00030-022-00754-7`), by **Makram Hamouda**, **Mohamed Ali Hamza**, and **Alessandro Palmieri**.

## Source & Attribution

- **Title**: *Blow-up and lifespan estimates for a damped wave equation in the Einstein-de Sitter spacetime with nonlinearity of derivative type*
- **Author(s)**: Makram Hamouda, Mohamed Ali Hamza, Alessandro Palmieri
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2102.01137 (`arXiv:2102.01137v2`); DOI: https://doi.org/10.1007/s00030-022-00754-7; arXiv math.AP (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes in Lean 4 (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) all mathematical results of Sections 1–4 of `arXiv:2102.01137v2` in namespace `Papers.arxiv_2102_01137` for the semilinear damped wave equation in the generalized Einstein–de Sitter spacetime:

$$u_{tt} - t^{-2k}\Delta u + \frac{\mu}{t} u_t = |u_t|^p \quad \text{in } \mathbb{R}^N \times [1, T), \qquad u(x, 1) = \varepsilon f(x),\quad u_t(x, 1) = \varepsilon g(x),$$

where $N \ge 1$, $k \in [0, 1)$, $\mu > 0$, and $1 < p \le p_E(N, k, \mu) := 1 + \frac{2}{(1 - k)(N - 1) + k + \mu}$.

- **Main Theorem (`Papers.arxiv_2102_01137.blowUp_lifespan_bound`, `Papers.arxiv_2102_01137.blowUp_lifespan_bound_cases`)**: For nontrivial nonnegative Cauchy data $(f, g) \in H^1(\mathbb{R}^N) \times L^2(\mathbb{R}^N)$ supported in $B(0, R)$ ($R > 0$), there exist $\varepsilon_0 > 0$ and $C > 0$ (independent of $\varepsilon$, $T$, $u$, $u_t$) such that for every $0 < \varepsilon \le \varepsilon_0$, any energy solution $(u, u_t)$ on $[1, T)$ satisfying finite-speed propagation $\mathrm{supp}(u(\cdot, t)) \subset \overline{B}(0, \phi_k(t) + R)$ blows up in finite time ($T \ne \top$) with upper lifespan bound
  $$T \le C \varepsilon^{-\frac{2(p - 1)}{2 - ((1 - k)(N - 1) + k + \mu)(p - 1)}} \quad (1 < p < p_E), \qquad T \le \exp\bigl(C \varepsilon^{-(p - 1)}\bigr) \quad (p = p_E).$$
  As in the paper, local existence of energy solutions is not separately proved; the theorem bounds the existence interval $[1, T)$ of every local energy solution satisfying the finite-speed propagation condition.
- **Formalization Notes**:
  - In the printed display of the integrated weak identity `\eqref{energysol2}`, a `+` between the two left-hand integrals is omitted and the nonlinear term prints `\psi(x, s)` instead of `\Phi(x, s)`. `IntegratedWeakEq` restores both, and `IsEnergySolution.weakEq_iff_integratedWeakEq` proves its exact equivalence with `\eqref{energysol2-21}`.
  - Lemma 3.2 (``) is stated in the paper for $r > 1$, whereas Section 4 invokes the cone-ball bound at $r = 1$; `exists_integral_closedBall_spaceTimeWeight_rpow_le` proves the estimate for all $r > 0$ and $t > 0$, with `exists_integral_closedBall_spaceTimeWeight_le` providing the $r = 1$ case directly.
  - Because an energy solution only satisfies $u_t \in L^p_{\mathrm{loc}}((1, T) \times \mathbb{R}^N)$, the auxiliary functionals $\mathcal{V}(t)$ and $H(t)$ are treated via local absolute continuity (`AbsolutelyContinuousOnInterval`) and almost-everywhere differentiation (Lebesgue differentiation), avoiding any unstated $C^1$ regularity on $u_t$.

## Section-to-Module Mapping

| Source Section / Labels | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| §1–§2 (`T-sys`, `Glassey`, `pT`, `pEpE`, `pEpT`, `critical-exp`, `xi`, `eq-v`, `def1`, `energysol2-21`, `energysol2`, `rem-supp`) | `Papers/arxiv_2102_01137/Defs.lean` | `L2Space`, `H1Space`, `criticalExp`, `scaleFun`, `classicalWaveEq_rescaled_iff`, `lifespanBound`, `WeakEq`, `IntegratedWeakEq`, `IsEnergySolution`, `HasCompactPropagation` |
| §2 (`def1`, `energysol2-21` ↔ `energysol2`, `rem-supp`) | `Papers/arxiv_2102_01137/WeakFormulation.lean` | `IsEnergySolution.ut_one`, `IsEnergySolution.weakEq_iff_integratedWeakEq`, `IsEnergySolution.integrableOn_utJoint_rpow`, `HasCompactPropagation.gradient_ae_eq_zero`, `HasCompactPropagation.ut_ae_eq_zero`, `HasCompactPropagation.nonlin_mul_weight_fubini`, `isEnergySolution_zero` |
| §3 (`lmabdaK`, `lambda`, `lem-supp`, `est-rho`, `lambda'lambda1`, `lambda'lambda`, `lambda'lambda2`, `est-double`, `est-double-1`) | `Papers/arxiv_2102_01137/BesselWeight.lean` | `besselWeight`, `ode_besselWeight`, `exists_besselWeight_bounds`, `tendsto_rpow_mul_deriv_div_besselWeight`, `exists_besselWeight_largeTime_double_bounds` |
| §3 (`test11`, `lambda-eq`, `lem1`, `psi`) | `Papers/arxiv_2102_01137/SpatialWeight.lean` | `spatialWeight`, `spaceTimeWeight`, `pde_spaceTimeWeight`, `exists_integral_closedBall_spaceTimeWeight_rpow_le`, `exists_integral_closedBall_spaceTimeWeight_le`, `setIntegral_closedBall_spaceTimeWeight_pos` |
| §3 (`F1def`, `F2def`, `Cfg`, `eq5bis`, `def23`, `eq6`, `F1`, `F1+bis2`, `G23+`, `F11`) | `Papers/arxiv_2102_01137/Functionals.lean` | `initDataConst`, `initDataConst_pos`, `functionalU`, `functionalV`, `IsEnergySolution.functionalV_add_mul_functionalU_eq`, `HasCompactPropagation.hasDerivWithinAt_functionalU`, `IsEnergySolution.exists_functionalU_lowerBound`, `IsEnergySolution.exists_functionalV_lowerBound` |
| §4 (nonautonomous superlinear ODI blow-up) | `Papers/arxiv_2102_01137/NonlinearODI.lean` | `odiTimeExponent`, `integral_rpow_neg_lt_of_ae_odi`, `exists_lifespan_rpow_le_of_ae_odi`, `exists_lifespan_exp_le_of_ae_odi`, `exists_lifespanBound_le_of_ae_odi` |
| §4 (`sec-ut`, `G2+bis55`–`G2-est`, `inequalityfornonlinearin`, `th_u_t`, non-vacuity) | `Papers/arxiv_2102_01137/BlowUp.lean` | `auxFunctionalH`, `IsEnergySolution.auxFunctionalH_le_functionalV`, `functionalV_rpow_le_nonlinWeightIntegral_mul`, `exists_nonlinWeightIntegral_odi_const`, `blowUp_lifespan_bound`, `blowUp_lifespan_bound_cases`, `exists_nondegenerate_cauchyData_and_blowUp_bound`, `exists_nondegenerate_cauchyData_and_blowUp_bound_subcritical` |
| Umbrella export | `Papers/arxiv_2102_01137.lean` | Public re-export of all seven modules |

## Verification

Build, linter, and module-system checks for the umbrella module:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2102_01137'
```

## Formalization Notes

Source: Makram Hamouda, Mohamed Ali Hamza, and Alessandro Palmieri, *Blow-up and lifespan estimates for a damped wave equation in the Einstein-de Sitter spacetime with nonlinearity of derivative type*, `arXiv:2102.01137v2` (DOI: `10.1007/s00030-022-00754-7`).
