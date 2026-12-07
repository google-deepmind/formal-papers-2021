# Formalization of `arXiv:2102.11795`: Unified Schrödinger Evolution of Superoscillations and Supershifts

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, propositions, theorems, corollaries, examples, and remarks in Yakir Aharonov, Jussi Behrndt, Fabrizio Colombo, and Peter Schlosser, *"A unified approach to Schrödinger evolution of superoscillations and supershifts"* (`arXiv:2102.11795`). Three localized statement discrepancies in the source text (concerning 1D slice local integrability of $A_1$ in Assumption 3.1 (iv), the positivity horizon of $a(t) = \beta(t)/(4\alpha(t))$ for the harmonic oscillator in Section 5 (III), and the standing exponential growth bound on $\varphi_\kappa$ in Theorem 5.1) are documented with machine-checked counterexamples and minimal repairs in [Formalization Notes](#formalization-notes).

## Formalization Notes

Target source: Yakir Aharonov, Jussi Behrndt, Fabrizio Colombo, and Peter Schlosser, *"A unified approach to Schrödinger evolution of superoscillations and supershifts"*, `arXiv:2102.11795` (`main.tex`).

All three statement discrepancies below admit localized hypothesis or time-horizon refinements under which all downstream results of the paper hold in full under standard Lean axioms.

---

### 1. One-Dimensional Slice Local Integrability of $A_1$ in Assumption 3.1 (iv)

- **Source location**: Assumption 3.1 (iv) (`main.tex:454`) and Step 2 of the proof of Theorem 3.4 (`main.tex:554-569`).
- **Note**: Assumption 3.1 (iv) states two-dimensional local integrability $A_1 \in L^1_{\mathrm{loc}}((0, T) \times \mathbb{R})$ (`main.tex:454`) for the prefactor bounding $\partial_x \widetilde{G}$, $\partial_x^2 \widetilde{G}$, and $\partial_t \widetilde{G}$ on $S_\alpha$. In Step 2 of Theorem 3.4 (`main.tex:554` and `main.tex:565`), however, the proof fixes an arbitrary $x \in \mathbb{R}$ and evaluates the one-dimensional slice integral $\int_{t_0}^t A_1(\tau, x)\,d\tau$ (and similarly fixes $t \in (0, T)$ and integrates $\xi \mapsto A_1(t, \xi)$ over $[x_0, x]$) to apply Fubini's theorem to $\partial_\tau G(\tau, x, y e^{i\alpha}) F(y e^{i\alpha})$ and $\partial_\xi^2 G(t, \xi, y e^{i\alpha}) F(y e^{i\alpha})$. Because two-dimensional $L^1_{\mathrm{loc}}((0, T) \times \mathbb{R})$ integrability is insensitive to modifications on a one-dimensional vertical or horizontal line of planar Lebesgue measure zero, $A_1 \in L^1_{\mathrm{loc}}((0, T) \times \mathbb{R})$ alone does not ensure that every vertical slice $t \mapsto A_1(t, x)$ belongs to $L^1_{\mathrm{loc}}((0, T))$ or every horizontal slice $x \mapsto A_1(t, x)$ belongs to $L^1_{\mathrm{loc}}(\mathbb{R})$.
- **Counterexample and formal verification**: For the free particle $V(t, x) = 0$ on $(0, \infty) \times \mathbb{R}$ with $G = G_{\mathrm{free}}$ (Equation (5.5), `main.tex:952`), define
  $$\widetilde{A}_1(t, x) \coloneqq \frac{1}{4\sqrt{\pi}\, t^{3/2}} + \mathbf{1}_{\{x = 0\}} |t - 1|^{-1}.$$
  Since $\mathbb{R} \times \{0\}$ has two-dimensional Lebesgue measure zero, $\widetilde{A}_1$ agrees almost everywhere on $(0, \infty) \times \mathbb{R}$ with $A_1^{\mathrm{free}}(t, x) = (4\sqrt{\pi}\, t^{3/2})^{-1}$, so $\widetilde{A}_1 \ge 0$, $\widetilde{A}_1 \in L^1_{\mathrm{loc}}((0, \infty) \times \mathbb{R})$, and $\widetilde{A}_1$ dominates $\partial_x \widetilde{G}$, $\partial_x^2 \widetilde{G}$, and $\partial_t \widetilde{G}$ everywhere on $(0, \infty) \times \mathbb{R} \times S_{\pi/4}$, yet the slice $t \mapsto \widetilde{A}_1(t, 0)$ is not integrable on the compact subinterval $[1, 2] \subset (0, \infty)$:
  - Counterexample theorem: `Papers.arxiv_2102_11795.freeParticle_perturbedA1_not_slice_locallyIntegrableOn` (`Papers/arxiv-2102.11795/GreensRegularity.lean`).
  - Non-vacuity witness for the repaired bundle: `Papers.arxiv_2102_11795.freeParticle_greensFunctionAssumptions` (`Papers/arxiv-2102.11795/ElementaryPotentials.lean`), as well as Potentials `(II)`–`(IV)`.
- **Formalization repair**: `Papers.arxiv_2102_11795.GreensFunctionAssumptions` (`Papers/arxiv-2102.11795/SchrodingerDefs.lean`) includes the slice local integrability fields `hA₁_slice_t : ∀ x : ℝ, LocallyIntegrableOn (fun t => A₁ t x) (timeInterval T)` and `hA₁_slice_x : ∀ t ∈ timeInterval T, LocallyIntegrableOn (fun x => A₁ t x) univ` alongside `hA₁_loc`. For all four benchmark potentials `(I)`–`(IV)` in Section 5, $A_1$ is jointly continuous on $(0, T) \times \mathbb{R}$, so all three local integrability conditions hold directly. Under `GreensFunctionAssumptions` alone (with no extra continuity hypotheses on $A_1$, $\widetilde{G}$, or $V$), `Papers.arxiv_2102_11795.greensFunction_isSchrodingerSolution` (`Papers/arxiv-2102.11795/GreensRegularity.lean`) establishes full $\mathrm{AC}_{1,2}((0, T) \times \mathbb{R})$ regularity, the almost-everywhere Schrödinger PDE on $(0, T) \times \mathbb{R}$, and pointwise initial-value convergence $\lim_{t \to 0^+} \Psi(t, x; F) = F(x)$.

---

### 2. Time Horizon $T$ for the Harmonic Oscillator Potential $V(t, x) = \lambda(t) x^2$

- **Source location**: Section 5, paragraph `(III)` (`main.tex:1009, 1020`) and Remark 5.2 (`main.tex:1043-1052`).
- **Note**: In `main.tex:1009` (and again in Remark 5.2, `main.tex:1046`), the time horizon $T > 0$ for the harmonic oscillator potential $V(t, x) = \lambda(t) x^2$ is described as the smallest positive zero of $\alpha$ (or $T = \infty$ if $\alpha$ has no positive zero), while `main.tex:1020` sets the quadratic phase coefficient to $a(t) = \frac{\beta(t)}{4\alpha(t)}$. Assumption 3.1 (ii) (`main.tex:436`) requires $a(t) > 0$ for every $t \in (0, T)$. Whenever $\beta$ vanishes on $(0, t_\alpha)$ before the first positive zero $t_\alpha$ of $\alpha$, $a(t) = \frac{\beta(t)}{4\alpha(t)}$ vanishes and becomes negative on $(\min\{t > 0 : \beta(t) = 0\}, t_\alpha)$ (and in Remark 5.2, `main.tex:1046`, $\tan(2\omega t)$ has a pole at $t = \frac{\pi}{4\omega} < \frac{\pi}{2\omega}$).
- **Counterexample and formal verification**: For the constant harmonic oscillator $V(t, x) = \omega^2 x^2$ with $\omega > 0$ (`main.tex:1044-1047`), the canonical ODE solutions with $\alpha(0) = \beta'(0) = 0$ and $\alpha'(0) = \beta(0) = 1$ are $\alpha(t) = \frac{\sin(2\omega t)}{2\omega}$ and $\beta(t) = \cos(2\omega t)$. The smallest positive zero of $\alpha$ is $t_\alpha = \frac{\pi}{2\omega}$, whereas at $t = \frac{\pi}{4\omega} \in (0, t_\alpha)$ one has $a\bigl(\frac{\pi}{4\omega}\bigr) = 0$ and on $\bigl(\frac{\pi}{4\omega}, \frac{\pi}{2\omega}\bigr)$ one has $a(t) = \frac{\omega}{2}\cot(2\omega t) < 0$:
  - Counterexample theorem: `Papers.arxiv_2102_11795.harmonicOscillator_constPos_phase_not_pos_on_alpha_horizon` (`Papers/arxiv-2102.11795/HarmonicOscillatorPotential.lean`).
  - Non-vacuity witnesses for the repaired horizon: `Papers.arxiv_2102_11795.harmonicOscillator_greensFunctionAssumptions` and `Papers.arxiv_2102_11795.harmonicOscillator_constPos_greensFunctionAssumptions` (`Papers/arxiv-2102.11795/HarmonicOscillatorPotential.lean`).
- **Formalization repair**: `Papers.arxiv_2102_11795.harmonicOscillatorTimeHorizon` (`Papers/arxiv-2102.11795/HarmonicOscillatorODE.lean`) defines $T \in (0, \infty]$ as the smallest positive zero of the product $\alpha \cdot \beta$ (or $\top = \infty$ if $\alpha(t)\beta(t) \ne 0$ for all $t > 0$). By continuity from $\alpha'(0) = 1$ and $\beta(0) = 1$, $T > 0$ always holds (`harmonicOscillatorTimeHorizon_pos`), both $\alpha(t) > 0$ and $\beta(t) > 0$ hold on $(0, T)$, and $T = \frac{\pi}{4\omega}$ for $V(t, x) = \omega^2 x^2$ (`harmonicOscillator_constPos_timeHorizon`) while $T = \infty$ for the inverted oscillator $V(t, x) = -\omega^2 x^2$ (`harmonicOscillator_constNeg_timeHorizon`).

---

### 3. Standing Exponential Growth Bound on $\varphi_\kappa$ in Theorem 5.1

- **Source location**: Section 5, Theorem 5.1 (`main.tex:925-938`).
- **Note**: In Sections 3 and 4, every wave-function existence, regularity, and supershift statement (Theorem 3.4 Equation (3.12), Theorem 3.6 Equation (3.27), and Theorem 4.5 Equation (4.9)) imposes an exponential norm bound $|\varphi_\kappa(z)| \le A(\kappa) e^{B(\kappa)|z|}$ for $z \in \Omega$ so that the Gaussian-regularized Fresnel integral $\Psi(t, x; F_n) = \lim_{\varepsilon \to 0^+} \int_{\mathbb{R}} e^{-\varepsilon y^2} G(t, x, y) F_n(y)\,dy$ converges. The statement of Theorem 5.1 (`main.tex:925-933`) restates the setup of Theorem 4.5 for Potentials `(I)`–`(IV)` and includes the exponentially weighted difference condition $\lim_{n\to\infty} \sup_{z \in \Omega} |F_n(z) - \varphi_\kappa(z)| e^{-C|z|} = 0$ (Equation (5.3)), which bounds the difference $F_n - \varphi_\kappa$ without bounding the individual functions $\varphi_\omega$ ($\omega \in \mathcal{O}$). If $\varphi_\omega$ grows faster than $e^{\varepsilon y^2}$ along $\mathbb{R}$, the regularized Fresnel integrals defining $\Psi(t, x; F_n)$ diverge for every $\varepsilon > 0$.
- **Counterexample and formal verification**: For `(I)` $V(t, x) = 0$, $\mathcal{O} = \mathbb{C}$, $\mathcal{U} = \mathbb{C} \setminus \{0\}$, $\Omega = \mathbb{C} \supseteq S_{\pi/4}$, $\varphi_\omega(z) = e^{z^3} + \omega$, $C_0(n) = 1$, $C_l(n) = 0$ ($l \ge 1$), $\kappa_l(n) = (n + 1)^{-1} \in \mathcal{U}$, and $\kappa = 0 \in \mathcal{O} \setminus \mathcal{U}$, one has $\sup_{z \in \mathbb{C}} |F_n(z) - \varphi_0(z)| e^{-0\cdot |z|} = (n + 1)^{-1} \to 0$. Yet for every $t > 0$, $\varepsilon > 0$, and $n \in \mathbb{N}$, the integrand $y \mapsto e^{-\varepsilon y^2} G_{\mathrm{free}}(t, 0, y) F_n(y)$ is not Lebesgue integrable on $\mathbb{R}$ (growing as $\exp(y^3 - \varepsilon y^2)$ as $y \to +\infty$), so `waveFunction` evaluates to $0$ by Bochner integral convention and $\lim_{t \to 0^+} \Psi(t, 0; F_n) = 0 \ne 1 + (n + 1)^{-1} = F_n(0)$:
  - Counterexample theorem: `Papers.arxiv_2102_11795.freeParticle_superexp_not_schrodingerSolution` (`Papers/arxiv-2102.11795/Applications.lean`).
  - Non-vacuity witness for the amended theorem: `Papers.arxiv_2102_11795.waveFunction_exponential_supershift_and_entire` (`Papers/arxiv-2102.11795/SupershiftEvolution.lean`) together with `Papers.arxiv_2102_11795.ApplicationPotential.greensFunctionAssumptions` (`Papers/arxiv-2102.11795/Applications.lean`) on the superoscillatory family $\varphi_\omega(z) = e^{i \omega z}$.
- **Formalization repair**: `Papers.arxiv_2102_11795.schrodinger_application_supershift` and `Papers.arxiv_2102_11795.schrodinger_application_supershift_of_sSup` (`Papers/arxiv-2102.11795/Applications.lean`) carry forward the standing exponential growth hypothesis `hφ_bound : ∀ ω ∈ O, ∀ z ∈ Ω, ‖φ ω z‖ ≤ A ω * Real.exp (B ω * ‖z‖)` (`0 ≤ A ω`, `0 ≤ B ω`) from Theorem 4.5 (Equation (4.9), `main.tex:795`).

## Source & Attribution

- **Title**: *A unified approach to Schrödinger evolution of superoscillations and supershifts*
- **Author(s)**: Yakir Aharonov, Jussi Behrndt, Fabrizio Colombo, Peter Schlosser
- **Copyright**: Copyright © 2021 Yakir Aharonov, Jussi Behrndt, Fabrizio Colombo, Peter Schlosser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.11795 (`arXiv:2102.11795v1`)
- **Published Version (DOI)**: `10.1007/s00028-022-00770-1` (https://doi.org/10.1007/s00028-022-00770-1)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Architecture

The paper develops a unified Green's-function and Fresnel contour-rotation framework for the time-dependent one-dimensional Schrödinger Cauchy problem
$$i \frac{\partial}{\partial t}\Psi(t, x) = \Bigl(-\frac{\partial^2}{\partial x^2} + V(t, x)\Bigr)\Psi(t, x), \qquad \lim_{t \to 0^+} \Psi(t, x) = F(x),$$
for exponentially bounded holomorphic initial data $F : \Omega \to \mathbb{C}$ on an open neighborhood $\Omega$ of a double sector $S_\alpha \subset \mathbb{C}$ ($\alpha \in (0, \pi/2)$), proving continuous dependence in compact-open topology on $[0, T) \times \mathbb{R}$, persistence of supershifts and superoscillations under time evolution, preservation of holomorphy in an external parameter $\kappa \in \mathcal{O}$, and explicit verification of the standing Green's-function assumptions for four benchmark potentials: `(I)` the free particle, `(II)` the time-dependent uniform electric field, `(III)` the time-dependent harmonic oscillator, and `(IV)` the reflectionless Pöschl–Teller potential.

| Module | Scope & Key Results |
|:--- |:--- |
| `FresnelSector.lean` | Double sectors $S_\alpha = S_\alpha^+ \cup (-S_\alpha^+)$, arc/line contour estimates, and Proposition 2.1 (`fresnelHalfLine_tendsto_of_expNormBound`, `fresnelHalfLine_tendsto_of_expImBound`). |
| `FresnelIntegrals.lean` | Shifted quadratic-phase contour rotation, Corollary 2.2 (`fresnelHalfLine_quadShift_tendsto_of_expNormBound`, `fresnelHalfLine_quadShift_tendsto_of_expImBound`), and Corollary 2.3 (`fresnelReal_quadShift_tendsto_of_expNormBound`, `fresnelReal_quadShift_tendsto_of_expImBound`). |
| `SchrodingerDefs.lean` | $\mathrm{AC}(I)$ (`IsAbsContOn`), $\mathrm{AC}_{1,2}((0, T) \times \mathbb{R})$ (`InAC12`), `IsSchrodingerPDE`, `IsSchrodingerSolution`, Assumption 3.1 (`GreensFunctionAssumptions`), and `waveFunction` (Equation (3.13)). |
| `GreensEvolution.lean` | Step 1 of Theorem 3.4 (`waveFunction_tendsto_rotatedIntegral`, `waveFunction_eq_rotatedIntegral`), linearity (`waveFunction_sum`), Remark 3.5 (`waveFunction_tendsto_improperIntegral_of_expImBound`), and complex `erf`/Cauchy derivative bounds. |
| `GreensInitial.lean` | Step 3 of Theorem 3.4 (`waveFunction_tendsto_initial`, Equation (3.14b)): integration by parts on $[y_1, y_2]$ and $t \to 0^+$ error-function asymptotics yielding $\lim_{t \to 0^+} \Psi(t, x; F) = F(x)$. |
| `GreensKernelDerivatives.lean` | Joint Borel measurability of rotated-contour Green's kernels and difference-quotient derivatives, measurability of `HasDerivAt` sets, and product-rule Gaussian-exponential derivative bounds. |
| `GreensAC12.lean` | Step 2 of Theorem 3.4 (`waveFunction_inAC12`): compact-rectangle Fubini swaps proving $\Psi(\cdot, \cdot; F) \in \mathrm{AC}_{1,2}((0, T) \times \mathbb{R})$. |
| `GreensRegularity.lean` | Full Theorem 3.4 (`greensFunction_isSchrodingerSolution`) and counterexample `freeParticle_perturbedA1_not_slice_locallyIntegrableOn` (Note 1). |
| `GreensConvergence.lean` | Shifted ray representation (`waveFunction_eq_shiftedRotatedIntegral`, Equation (3.29)) and Theorem 3.6 (`waveFunction_tendsto_uniformlyOn_compact`, `waveFunction_tendsto_uniformlyOn_compact_of_sSup`). |
| `SuperoscillationExponentials.lean` | Definition 4.1 (`AdmitsSupershift`), Example 4.3 (`superoscExponential_sum_eq_pow`, `superoscExponential_tendsto_weightedSup`, `superoscExponential_admitsSupershift`), and Remark 4.4 (`IsSuperoscillating`, `IsSuperoscillating.admitsSupershift`). |
| `SupershiftEvolution.lean` | Theorem 4.5 (`waveFunction_supershift_property`), Remark 4.6 (`waveFunction_admitsSupershift`), Theorem 4.7 (`differentiableOn_waveFunction_param`), and Corollary 4.8 (`waveFunction_exponential_supershift_and_entire`). |
| `ElectricFieldODE.lean` | Construction and regularity of the uniform electric field transport coefficients $\alpha(t), \beta(t)$ (Equation (5.7)). |
| `ElementaryPotentials.lean` | Section 5, Potentials `(I)` and `(II)`: `freeParticleGreen`, `freeParticle_greensFunctionAssumptions`, `electricFieldGreen`, and `electricField_greensFunctionAssumptions`. |
| `HarmonicOscillatorODE.lean` | Global Picard–Lindelöf existence/uniqueness for $y''(t) = -4\lambda(t)y(t)$ (`exists_harmonicOscillatorCoeff`), Wronskian identity (`harmonicOscillator_wronskian`), and `harmonicOscillatorTimeHorizon`. |
| `HarmonicOscillatorPotential.lean` | Section 5, Potential `(III)` and Remark 5.2: `harmonicOscillator_greensFunctionAssumptions`, constant-frequency specializations (`harmonicOscillator_constPos_eq`, `harmonicOscillator_constNeg_eq`), and counterexample `harmonicOscillator_constPos_phase_not_pos_on_alpha_horizon` (Note 2). |
| `PoschlTellerSpecial.lean` | Holomorphic continuation $Q_l^m(z) = P_l^m(\tanh z)$ on $\mathbb{C} \setminus i\pi(\mathbb{Z} + 1/2)$, ODE (`poschlTellerQ_ode`), sector bound (`norm_poschlTellerQ_le`), and auxiliary kernel $R(t, z)$ (`poschlTellerR`). |
| `PoschlTellerKernel.lean` | Heat-type PDE and sector-uniform exponential derivative bounds for the Pöschl–Teller mode kernels. |
| `PoschlTellerLegendre.lean` | Holomorphic associated Legendre hyperbolic addition and sum identities (`poschlTellerQ_cosh_sum`, `poschlTellerQ_sinh_sum`, `poschlTellerQ_boundary_sum`). |
| `PoschlTellerPDE.lean` | `poschlTellerPotential`, `poschlTellerGreen` (Equation (5.11)), and verification of `IsSchrodingerPDE` (`poschlTeller_isSchrodingerPDE`). |
| `PoschlTellerPotential.lean` | Section 5, Potential `(IV)`: `poschlTeller_greensFunctionAssumptions`. |
| `Applications.lean` | Section 5, Theorem 5.1 (`ApplicationPotential`, `schrodinger_application_supershift`, `schrodinger_application_supershift_of_sSup`) and counterexample `freeParticle_superexp_not_schrodingerSolution` (Note 3). |

## Source-to-Lean Correspondence Summary

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2102_11795`) |
|:--- |:--- |
| Sector $S_\alpha^+$ ((2.2), `:165`) & Double sector $S_\alpha$ ((2.13), `:347`) | `sectorPlus`, `doubleSector` |
| Proposition 2.1 (`:163`) | `fresnelHalfLine_tendsto_of_expNormBound`, `fresnelHalfLine_tendsto_of_expImBound` |
| Corollary 2.2 (`:279`) | `fresnelHalfLine_quadShift_tendsto_of_expNormBound`, `fresnelHalfLine_quadShift_tendsto_of_expImBound` |
| Corollary 2.3 (`:344`) | `fresnelReal_quadShift_tendsto_of_expNormBound`, `fresnelReal_quadShift_tendsto_of_expImBound` |
| $\mathrm{AC}(I)$ and $\mathrm{AC}_{1,2}((0, T) \times \mathbb{R})$ ((3.1)–(3.2), `:400-405`) | `IsAbsContOn`, `InAC12` |
| Schrödinger Cauchy problem ((3.3), `:409-414`) | `IsSchrodingerPDE`, `IsSchrodingerSolution` |
| Assumption 3.1 (`:422-460`) & Remarks 3.2–3.3 (`:465-481`) | `GreensFunctionAssumptions` (with slice local integrability; see `## Formalization Notes` §1) |
| Wave function $\Psi(t, x; F)$ ((3.13), `:491`) | `waveFunction`, `waveFunctionExt` |
| Theorem 3.4 (`:484-499`) | `waveFunction_tendsto_rotatedIntegral`, `waveFunction_inAC12`, `waveFunction_tendsto_initial`, `greensFunction_isSchrodingerSolution` |
| Remark 3.5 (`:502-517`) | `waveFunction_tendsto_improperIntegral_of_expImBound` |
| Theorem 3.6 (`:672-701`) | `waveFunction_tendsto_uniformlyOn_compact`, `waveFunction_tendsto_uniformlyOn_compact_of_sSup` |
| Definition 4.1 (`:711-726`) & Remark 4.2 (`:728-736`) | `supershiftApprox`, `AdmitsSupershift` |
| Example 4.3 (`:738-761`) | `superoscCoeff`, `superoscFreq`, `superoscExponential_sum_eq_pow`, `superoscExponential_tendsto_weightedSup`, `superoscExponential_admitsSupershift` |
| Remark 4.4 (`:765-784`) | `maxOscillationFreq`, `IsSuperoscillating`, `IsSuperoscillating.admitsSupershift` |
| Theorem 4.5 (`:795-818`) | `waveFunction_supershift_property` |
| Remark 4.6 (`:820-823`) | `waveFunction_admitsSupershift` |
| Theorem 4.7 (`:828-864`) | `differentiableOn_waveFunction_param` |
| Corollary 4.8 (`:868-899`) | `waveFunction_exponential_supershift_and_entire` |
| Theorem 5.1 (`:910-942`) | `ApplicationPotential`, `schrodinger_application_supershift`, `schrodinger_application_supershift_of_sSup` (see `## Formalization Notes` §3) |
| Section 5 `(I)` Free particle ((5.5), `:950-965`) | `freeParticleGreen`, `freeParticle_greensFunctionAssumptions` |
| Section 5 `(II)` Uniform electric field ((5.6), `:967-998`) | `electricFieldAlpha`, `electricFieldBeta`, `electricFieldGreen`, `electricField_greensFunctionAssumptions` |
| Section 5 `(III)` Harmonic oscillator ((5.8), `:1000-1041`) | `harmonicOscillatorAlpha`, `harmonicOscillatorBeta`, `harmonicOscillatorTimeHorizon`, `harmonicOscillatorGreen`, `harmonicOscillator_greensFunctionAssumptions` (see `## Formalization Notes` §2) |
| Remark 5.2 (`:1043-1052`) | `harmonicOscillator_constPos_eq`, `harmonicOscillator_constPos_timeHorizon`, `harmonicOscillator_constPos_greensFunctionAssumptions`, `harmonicOscillator_constNeg_eq`, `harmonicOscillator_constNeg_timeHorizon`, `harmonicOscillator_constNeg_greensFunctionAssumptions` |
| Section 5 `(IV)` Pöschl–Teller potential ((5.11), `:1054-1130`) | `poschlTellerPotential`, `poschlTellerQ`, `poschlTellerR`, `poschlTellerGreen`, `poschlTeller_isSchrodingerPDE`, `poschlTeller_greensFunctionAssumptions` |
