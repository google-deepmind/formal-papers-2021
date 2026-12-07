# Oscillation time and damping coefficients in a nonlinear pendulum (`arXiv:2101.09400`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jaime Arango, *"Oscillation time and damping coefficients in a nonlinear pendulum"* (`arXiv:2101.09400`, `math.CA`, submitted 22 January 2021, revised 24 June 2021; MSC2020: `34C15`, `34C25`).

## Scope

- **Scope**: Complete formalization of all mathematical definitions (`IsPendulumPhaseSol`, `HasSofteningRestoringForce`, `halfOscillationTime`, `oscillationTime` defined dynamically as the next local maximum of `pendulumX`), standing hypotheses, lemmas, theorems, and concrete models (the mathematical pendulum and the unforced softening Duffing oscillator) in `main.tex` (`arXiv:2101.09400`, 24 June 2021 revision), together with formal counterexamples and sharp asymptotic corrections recorded in `## Formalization Notes`. Numerical plots (`Figure 1` and `Figure 2`) are not formalized as numerical simulations, though the analytical results they illustrate are proved in full.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 1, Eq. (1), Assumption 1.1 | [`Defs.lean`](Papers/arxiv_2101_09400/Defs.lean) | `HasSofteningRestoringForce`, `pendulumRHS`, `IsPendulumPhaseSol`, `pendulumEnergy`, `pendulumPhaseFlow`, `exists_forward_pendulum_sol_and_stable`, `pendulum_sol_unique_on_Icc` |
| Sec. 2, Eqs. (2)–(6), Lemma 2.1 | [`Conservative.lean`](Papers/arxiv_2101_09400/Conservative.lean) | `duhamelForcedX`, `duhamelForcedV`, `pendulum_variation_of_parameters`, `conservative_small_amplitude_estimate`, `conservative_time_reflection` |
| Sec. 2, Eqs. (7)–(8), half-oscillation time `τ̂` and full oscillation time `τ` | [`OscillationTime.lean`](Papers/arxiv_2101_09400/OscillationTime.lean) | `polarRadiusRHS`, `polarThetaRHS`, `exists_lifted_polar_angle`, `IsHalfOscillationTime`, `halfOscillationTime`, `halfOscillationAmp`, `IsOscillationTime`, `oscillationTime`, `oscillationTime_eq_add_halfOscillationTime`, `oscillationTime_conservative_eq` |
| Sec. 2, Lemma 2.2 & inequality `τ(x₀, α) > τ_l` | [`HalfPeriodAsymptotics.lean`](Papers/arxiv_2101_09400/HalfPeriodAsymptotics.lean) | `halfOscillationTime_eq_integral`, `halfOscillationTime_gt`, `oscillationTime_gt`, `halfOscillationTime_conservative_asymptotic`, `tendsto_halfOscillationTime_conservative_sub_div_sq` |
| Sec. 3, Eqs. (9)–(10), variational derivatives `(∂x/∂α, ∂v/∂α)` | [`Variational.lean`](Papers/arxiv_2101_09400/Variational.lean) | `variationalCoeff`, `variationalRHS`, `variationalPhaseFlow`, `variational_eq_duhamel`, `variational_conservative_eq_integral`, `hasDerivAt_pendulumX_alpha`, `hasDerivAt_pendulumV_alpha` |
| Sec. 3, Eq. (11) & cubic trajectory / variational expansion | [`HeavyLifting.lean`](Papers/arxiv_2101_09400/HeavyLifting.lean) | `varLeadingX`, `varLeadingV`, `varSecondV`, `conservativeCubicX`, `varThirdV`, `conservative_fourth_order_trajectory` |
| Sec. 3, Lemma 3.1 | [`HeavyLiftingAsymptotics.lean`](Papers/arxiv_2101_09400/HeavyLiftingAsymptotics.lean) | `variationalX_conservative_pos`, `variationalX_conservative_asymptotic`, `variationalV_conservative_asymptotic`, `variationalV_halfOscillationTime_asymptotic`, `variationalV_halfOscillationTime_pos` |
| Sec. 2–3, uniform amplitude threshold `δ` and blow-up `lim_{α → 1⁻} τ(x₀, α) = ∞` | [`UniformOscillationBound.lean`](Papers/arxiv_2101_09400/UniformOscillationBound.lean) | `exists_uniform_halfOscillationTime_and_lower_bound`, `oscillationTime_uniform_lower_bound`, `oscillationTime_uniform_eq_add`, `tendsto_oscillationTime_atTop` |
| Sec. 3, continuity and monotonicity prerequisites for Theorem 3.1 | [`OscillationTimeRegularity.lean`](Papers/arxiv_2101_09400/OscillationTimeRegularity.lean) | `pendulum_joint_lipschitz`, `continuousOn_halfOscillationTime`, `continuousOn_halfOscillationAmp`, `continuousOn_oscillationTime`, `halfOscillationTime_conservative_strictMono` |
| Sec. 3–4, Theorem 3.1 & concrete models (`sin x`, `-a x^2`) | [`MainTheorem.lean`](Papers/arxiv_2101_09400/MainTheorem.lean) | `exists_positive_min_oscillationTime`, `exists_positive_min_oscillationTime_mathPendulum`, `exists_positive_min_oscillationTime_duffing` |
| Formalization notes counterexamples (Lemma 2.2, Eq. (11), Lemma 3.1) | [`Errata.lean`](Papers/arxiv_2101_09400/Errata.lean) | `erratum_halfOscillationTime_duffing_counterexample`, `erratum_variationalV_duffing_counterexample` |

## Formalization Notes

All line references below refer to the compiled LaTeX source `main.tex` (`arXiv:2101.09400`, 24 June 2021 revision).

### 1. Quadratic coefficient in Lemma 2.2

- **Source location**: `arXiv:2101.09400` (24 June 2021 revision), Section 2, Lemma 2.2 (`main.tex` lines 159, 190, 199).
- **Note**: Lemma 2.2 states
  $$\lim_{x_0 \to 0^{+}} \hat{\tau}(x_0, 0) = \pi + \frac{a\,\pi}{8}\, x_0^2 + o(x_0^3).$$
  In the proof (`main.tex` line 190), under the lifted polar coordinates $x = r \sin\theta$, $v = r \cos\theta$ ($\theta(0) = \pi/2$, mapping $t \in (0, \pi)$ to $\theta \in (\pi/2, 3\pi/2)$ with $t(\theta) = \theta - \pi/2 + O(x_0^2)$, $\cos t(\theta) = \sin\theta + O(x_0^2)$, and $x(t(\theta)) = x_0 \sin\theta + O(|x_0|^3)$), substituting $x(t(\theta))$ into $\sin^2 \theta\, f(x(t(\theta))) = -a \sin^2 \theta\, x(t(\theta))^2 + O(|x_0|^4)$ gives $-a x_0^2 \sin^4\theta + O(|x_0|^4)$, whereas `main.tex` line 190 writes $\sin^2 \theta \cos^2 t(\theta)$ and line 199 evaluates $\int_0^\pi 2a \sin^2 \theta \cos^2 \theta\, d\theta = \frac{2a\pi}{8}$ in place of $\int_{\pi/2}^{3\pi/2} 2a \sin^4 \theta\, d\theta = \frac{3a\pi}{4}$ (equivalently $\int_0^\pi \sin^4\theta\, d\theta = \frac{3\pi}{8}$ vs. $\int_0^\pi \sin^2\theta \cos^2\theta\, d\theta = \frac{\pi}{8}$). Hence the true quadratic coefficient is $\frac{3 a \pi}{8}$ rather than $\frac{a \pi}{8}$.
- **Lean counterexample & sharp statement**:
  - `Papers.arxiv_2101_09400.erratum_halfOscillationTime_duffing_counterexample` (`Papers/arxiv_2101_09400/Errata.lean`) proves on the softening Duffing restoring force `duffingRestoringForce 1` ($f(x) = -x^2$, $a = 1$) that `(τ̂(x₀, 0) - π) / x₀ ^ 2` does not converge to `π / 8` as `x₀ → 0⁺`.
  - `Papers.arxiv_2101_09400.halfOscillationTime_conservative_asymptotic` and `tendsto_halfOscillationTime_conservative_sub_div_sq` (`Papers/arxiv_2101_09400/HalfPeriodAsymptotics.lean`) establish the sharp asymptotic $\hat{\tau}(x_0, 0) = \pi + \frac{3 a \pi}{8} x_0^2 + O(x_0^4)$ and $\lim_{x_0 \to 0^+} (\hat{\tau}(x_0, 0) - \pi)/x_0^2 = \frac{3 a \pi}{8}$.

### 2. Cubic coefficient in Equation (11) and Lemma 3.1

- **Source location**: `arXiv:2101.09400` (24 June 2021 revision), Section 3, Equation (11) (`main.tex` lines 266–267) and the proof of Lemma 3.1 (`main.tex` lines 283–285, 303).
- **Note**: In the variation-of-parameters formula (10) at $\alpha = 0$, the integrand contains $-2 v(s) + G(x(s)) X(s)$. Because $v(s) = -x_0 \sin s + v_3(s) + O(|x_0|^4)$ where $v_3(s) = a x_0^3 \bigl(\frac{11}{32} \sin s + \frac{3}{8} s \cos s + \frac{3}{32} \sin 3s\bigr)$ is of order $O(|x_0|^3)$, the term $-2 v_3(s)$ contributes at the same order $O(|x_0|^3)$ as $G(x(s)) X_1(s) = 3 a x_0^2 \cos^2 s\, X_1(s)$ in both Equation (11) and $V(t)$. Omitting $-2 v_3(s)$ in Equation (11) and $V(t)$ (together with using $\frac{a \pi}{8}$ instead of $\frac{3 a \pi}{8}$ in $V_1(\hat{\tau}) = -\frac{3 a \pi^2}{8} x_0^3 + O(|x_0|^4)$) yields a combined leading coefficient of $-\frac{a \pi^2}{8} + \frac{9 a \pi^2}{16} = \frac{7 a \pi^2}{16}$ for $V(\hat{\tau}(x_0, 0), x_0, 0)$, whereas including $V_3(\pi) = -2 \int_0^\pi \cos(\pi - s) v_3(s)\, ds = \frac{3 a \pi^2}{16} x_0^3$ gives $-\frac{3 a \pi^2}{8} + \frac{9 a \pi^2}{16} + \frac{3 a \pi^2}{16} = \frac{3 a \pi^2}{8}$. The strict positivity $V(\hat{\tau}(x_0, 0), x_0, 0) > 0$ asserted by Lemma 3.1 remains valid.
- **Lean counterexample & sharp statement**:
  - `Papers.arxiv_2101_09400.erratum_variationalV_duffing_counterexample` (`Papers/arxiv_2101_09400/Errata.lean`) proves on `duffingRestoringForce 1` ($a = 1$) that `V(τ̂(x₀, 0), x₀, 0) / x₀ ^ 3` does not converge to `7 * π ^ 2 / 16` as `x₀ → 0⁺`.
  - `Papers.arxiv_2101_09400.variationalV_halfOscillationTime_asymptotic` and `variationalV_halfOscillationTime_pos` (`Papers/arxiv_2101_09400/HeavyLiftingAsymptotics.lean`) prove $V(\hat{\tau}(x_0, 0), x_0, 0) = \frac{3 a \pi^2}{8} x_0^3 + O(x_0^4)$ and $V(\hat{\tau}(x_0, 0), x_0, 0) > 0$ for $0 < x_0 \ll 1$.

### 3. Chain-rule derivative $\partial_\alpha \hat{x}_0$ in the proof of Theorem 3.1

- **Source location**: `arXiv:2101.09400` (24 June 2021 revision), Section 3, proof of Theorem 3.1 (`main.tex` lines 334–342).
- **Note**: For $\hat{x}_0(\alpha, x_0) = -x(\hat{\tau}(\alpha, x_0), x_0, \alpha)$, differentiating with respect to $\alpha$ gives
  $$\frac{\partial \hat{x}_0}{\partial \alpha} = -\frac{\partial x}{\partial t}(\hat{\tau}, x_0, \alpha)\,\frac{\partial \hat{\tau}}{\partial \alpha} - X(\hat{\tau}, x_0, \alpha) = -X(\hat{\tau}, x_0, \alpha)$$
  since $\frac{\partial x}{\partial t}(\hat{\tau}, x_0, \alpha) = v(\hat{\tau}, x_0, \alpha) = 0$. Line 338 writes $\frac{\partial \hat{x}_0}{\partial \alpha} = v(\hat{\tau}, x_0) = 0$ and omits the $-X(\hat{\tau}, x_0, \alpha)$ term. Differentiating $\tau(\alpha, x_0) = \hat{\tau}(\alpha, x_0) + \hat{\tau}(\alpha, \hat{x}_0(\alpha, x_0))$ yields
  $$\frac{\partial \tau}{\partial \alpha}(\alpha, x_0) = \frac{\partial \hat{\tau}}{\partial \alpha}(\alpha, x_0) + \frac{\partial \hat{\tau}}{\partial \alpha}(\alpha, \hat{x}_0) + \frac{\partial \hat{x}_0}{\partial \alpha}(\alpha, x_0)\, \frac{\partial \hat{\tau}}{\partial x_0}(\alpha, \hat{x}_0)$$
  (where line 334 inadvertently writes a minus sign and $\frac{\partial \hat{\tau}}{\partial \alpha}$ instead of $\frac{\partial \hat{\tau}}{\partial x_0}$, as well as appending `= 0`, and line 342 inadvertently writes $\frac{\partial \hat{x}_0}{\partial \alpha}$ instead of $\frac{\partial \hat{\tau}}{\partial \alpha}$). At $\alpha = 0$, since $\hat{x}_0(0, x_0) = x_0$, $X(\hat{\tau}(x_0, 0), x_0, 0) = \pi x_0 + O(x_0^3)$, and $\frac{\partial \hat{\tau}}{\partial x_0}(x_0, 0) = \frac{3 a \pi}{4} x_0 + O(x_0^3)$, the chain-rule term $+\frac{\partial \hat{x}_0}{\partial \alpha}\frac{\partial \hat{\tau}}{\partial x_0}$ equals $-\frac{3 a \pi^2}{4} x_0^2 + O(x_0^3)$, which is of the same quadratic order $O(x_0^2)$ as $2\,\frac{\partial \hat{\tau}}{\partial \alpha}(x_0, 0) = -\frac{3 a \pi^2}{4} x_0^2 + O(x_0^3)$ and reinforces the negative sign $\frac{\partial \tau}{\partial \alpha}(x_0, 0) = -\frac{3 a \pi^2}{2} x_0^2 + O(x_0^3) < 0$. The statement of Theorem 3.1 holds in full.
- **Lean formalization**:
  - `Papers.arxiv_2101_09400.exists_positive_min_oscillationTime` (`Papers/arxiv_2101_09400/MainTheorem.lean`) proves Theorem 3.1 directly from the dynamical two-half-period identity $\tau(x_0, \alpha) = \hat{\tau}(x_0, \alpha) + \hat{\tau}(\hat{x}_0(x_0, \alpha), \alpha)$, the strict decrease $\hat{\tau}(y, \alpha_1) < \hat{\tau}(y, 0)$ for $y \in [x_0/2, x_0]$, the amplitude contraction $\hat{x}_0(x_0, \alpha_1) < x_0$, and the strict monotonicity of $y \mapsto \hat{\tau}(y, 0)$.

## Source & Attribution

- **Title**: *Oscillation time and damping coefficients in a nonlinear pendulum*
- **Author / Creator**: Jaime Arango
- **Copyright**: Copyright © 2021 Jaime Arango (retained under Creative Commons Attribution 4.0 International).
- **Source**: <https://arxiv.org/abs/2101.09400> (`arXiv:2101.09400v2`, `math.CA`, submitted 22 January 2021, revised 24 June 2021)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties pursuant to Section 5 of CC BY 4.0.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2101_09400/` (`Papers/arxiv_2101_09400.lean`) and the accompanying `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement of this formalization or adaptation by Jaime Arango is implied.
