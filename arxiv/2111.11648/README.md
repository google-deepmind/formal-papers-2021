# Formalization of `arXiv:2111.11648` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical definitions, variational derivations, traveling-wave reductions, supersonic obstruction theorems, augmented phase-field regularizations, and Maxwell stress correspondences in Janel Chua, Vaibhav Agrawal, Timothy Breitzman, George Gazonas, and Kaushik Dayal, *"Phase-Field Modeling and Peridynamics for Defect Dynamics, and an Augmented Phase-Field Model with Viscous Stresses"* (`arXiv:2111.11648`, published in *Journal of the Mechanics and Physics of Solids*, 2022).

## Formalization Notes

Formalization notes and statement discrepancies identified in the compiled LaTeX source of Janel Chua, Vaibhav Agrawal, Timothy Breitzman, George Gazonas, and Kaushik Dayal, *"Phase-Field Modeling and Peridynamics for Defect Dynamics, and an Augmented Phase-Field Model with Viscous Stresses"* (`arXiv:2111.11648`, `manuscript.tex`).

### 1. Subsonic Mach-number range typo (`manuscript.tex`, Section 2.2 ``, line 366)

- **Compiled statement**: In the paragraph immediately following Figure 3 (``), the subsonic regime is printed as:
  $$1 < M_2 := \frac{\dot{s}}{c_2} \leq 1$$
  whereas the next paragraph (line 368) and Section 2.1 (line 294, $-c_2 < \dot{s} < c_2$) give the intended range $-1 < M_2 \leq 1$.
- **Note**: Because $1 < M_2$ and $M_2 \leq 1$ are contradictory over $\mathbb{R}$, the literal interval $1 < M_2 \leq 1$ is empty.
- **Formalized counterexample & repair**: In [`Papers/arxiv_2111_11648/ClassicalInterfaces.lean`](Papers/arxiv_2111_11648/ClassicalInterfaces.lean), `Papers.arxiv_2111_11648.not_exists_mach_gt_one_le_one` proves $\neg\exists M_2 \in \mathbb{R},\, 1 < M_2 \land M_2 \leq 1$, while `Papers.arxiv_2111_11648.exists_mach_subsonic_range` establishes nonemptiness of the intended subsonic interval $-1 < M_2 \leq 1$.

### 2. Sign in the strain-gradient driving force formula (`manuscript.tex`, Section 2.3.1 ``, line 458)

- **Compiled statement**: Equation `\eqref{eqn:strain-grad-f}` prints:
  $$f = W(\mathcal{E}^{+\infty}) - W(\mathcal{E}^{-\infty}) + \frac{\hat{\sigma}(\mathcal{E}^{+\infty}) + \hat{\sigma}(\mathcal{E}^{-\infty})}{2}\bigl(\mathcal{E}^{+\infty} - \mathcal{E}^{-\infty}\bigr)$$
  with a $+$ sign before the average-stress work term.
- **Note**: Under the paper's jump convention $\llbracket g \rrbracket = g^+ - g^-$ (`manuscript.tex`, line 245) and the classical Abeyaratne–Knowles driving force (`\eqref{eqn:classical-driving-force}`, line 377),
  $$f = \llbracket W(\epsilon) \rrbracket - \frac{\hat{\sigma}(\epsilon^+) + \hat{\sigma}(\epsilon^-)}{2}\llbracket \epsilon \rrbracket = W(\mathcal{E}^{+\infty}) - W(\mathcal{E}^{-\infty}) - \frac{\hat{\sigma}(\mathcal{E}^{+\infty}) + \hat{\sigma}(\mathcal{E}^{-\infty})}{2}\bigl(\mathcal{E}^{+\infty} - \mathcal{E}^{-\infty}\bigr)$$
  has a $-$ sign so that $f = 0$ at Maxwell equilibrium ($\llbracket W(\epsilon) - \sigma_M \epsilon \rrbracket = 0$). With the printed $+$ sign, $f$ does not vanish at Maxwell stress.
- **Formalized counterexample & repair**: In [`Papers/arxiv_2111_11648/StrainGradient.lean`](Papers/arxiv_2111_11648/StrainGradient.lean), for the paper's benchmark parameters $(E_1, E_2, \varepsilon_{1m}, \varepsilon_{2m}) = (5, 1, 1, 2)$ and Maxwell equilibrium strains $\varepsilon^- = \sqrt{10}/5$, $\varepsilon^+ = \sqrt{10}$ (where $\hat{\sigma}(\varepsilon^-) = \hat{\sigma}(\varepsilon^+) = \sqrt{10}$), `Papers.arxiv_2111_11648.strainGradDrivingForceLiteral_benchmark` and `strainGradDrivingForceLiteral_benchmark_ne_zero` prove that the literal printed expression evaluates to $16 \neq 0$, whereas `Papers.arxiv_2111_11648.strainGradDrivingForce_benchmark` proves that the corrected driving force evaluates to $0$.

### 3. Notation note on far-field strain superscripts (`manuscript.tex`, Appendix A ``, lines 1272–1276)

- **Compiled text**: In lines 1272 and 1276 of Appendix A, the labels $\epsilon^-$ and $\epsilon^+$ are written with $\sigma_M = E_1 \epsilon^+ = E_2 \epsilon^-$ and energy $\frac{1}{2}E_2 \epsilon^{-2} + \Delta\Psi - \sigma_M \epsilon^- = \frac{1}{2}E_1 \epsilon^{+2} - \sigma_M \epsilon^+$, reversing the superscript assignment from line 1256 ($\sigma_M = E_1 \epsilon^- = E_2 \epsilon^+$). Because each strain is consistently paired with its corresponding phase modulus ($E_1$ for phase 1 and $E_2$ for phase 2), the resulting Maxwell stress formula $\sigma_M = \sqrt{2\Delta\Psi / (1/E_2 - 1/E_1)}$ is unaffected; [`Papers/arxiv_2111_11648/EnergyCorrespondence.lean`](Papers/arxiv_2111_11648/EnergyCorrespondence.lean) preserves the canonical phase-1 ($\epsilon^- = \sigma/E_1$) and phase-2 ($\epsilon^+ = \sigma/E_2$) convention of line 1256 throughout.

## Source & Attribution

- **Title**: *Phase-Field Modeling and Peridynamics for Defect Dynamics, and an Augmented Phase-Field Model with Viscous Stresses*
- **Author(s)**: Janel Chua, Vaibhav Agrawal, Timothy Breitzman, George Gazonas, Kaushik Dayal
- **Copyright**: Copyright © 2021 Janel Chua, Vaibhav Agrawal, Timothy Breitzman, George Gazonas, Kaushik Dayal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.11648 (`arXiv:2111.11648v1`); DOI: https://doi.org/10.1016/j.jmps.2021.104716; *Journal of the Mechanics and Physics of Solids* (Elsevier)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside inside `namespace Papers.arxiv_2111_11648` and are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- The formalization covers every analytical model, equation, derivation, impossibility argument, and benchmark parameter evaluation across Sections 1–6 and Appendix A of `manuscript.tex`, including discrete least-squares quadrature functionals and non-vacuity solution witnesses. Finite-element/time-stepping numerical simulation plots reported in figures are outside the deductive scope of the formalization.
- Two minor statement discrepancies in `manuscript.tex` (`1 < M_2 ≤ 1` in Section 2.2 and a `+` sign typo in Equation `\eqref{eqn:strain-grad-f}` of Section 2.3.1) are documented with formal counterexamples and repairs in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| [`ConstitutiveResponse.lean`](Papers/arxiv_2111_11648/ConstitutiveResponse.lean) | Section 2.1 (``, ``) | Regularized Heaviside $H_l(x) = \frac{1}{2}(1 + \tanh(x/l))$ (monotonicity, derivatives, sharp-interface limits, exponential tail bounds), trilinear stress-strain law $\hat{\sigma}(\varepsilon)$ and $C^1$ strain energy $W(\varepsilon) = \int_0^\varepsilon \hat{\sigma}(t)\,dt$, sonic speeds $c_1, c_2$, Mach number, and subsonic/supersonic predicates. |
| [`ClassicalInterfaces.lean`](Papers/arxiv_2111_11648/ClassicalInterfaces.lean) | Section 2.2 (``) | Quasistatic balance $\partial_x \sigma = 0$, $\llbracket \sigma \rrbracket = 0$, single-interface nonuniqueness family, load/displacement-control intervals, dynamic balance $\partial_x \sigma = \rho \partial_{tt} u$, Rankine–Hugoniot jump $\llbracket \sigma \rrbracket = \rho \dot{s}^2 \llbracket \partial_x u \rrbracket$, chord slope bound $|\dot{s}| < c_1$, classical driving force $f$, and thermodynamic exclusion of $M_2 < -1$. |
| [`StrainGradient.lean`](Papers/arxiv_2111_11648/StrainGradient.lean) | Section 2.3 (``) | Viscosity-capillarity stress and fourth-order PDE, traveling-wave reduction and first integral, far-field chord balance, corrected driving force and Maxwell equilibrium evaluation, continuous/discrete least-squares residuals, and ratio $\omega = 2\sqrt{\lambda}/\nu$. |
| [`Peridynamics.lean`](Papers/arxiv_2111_11648/Peridynamics.lean) | Section 3 (``) | Gaussian-weighted dissipative bond force $\mathsf{f}(\delta u, \partial_t \delta u, \delta x)$, second-moment normalization, invariance of homogeneous stress response across $(l_0, \nu_b, c_2)$, Fubini cut-stress identities, traveling-wave reduction, and interior $L^2$ / discrete residuals. |
| [`PhaseFieldModels.lean`](Papers/arxiv_2111_11648/PhaseFieldModels.lean) | Section 4 (``) | Modulated modulus $E(\phi)$, Standard Phase-Field Model (SPFM) double-well energy, Euler–Lagrange first variations and evolution system, Dynamic Phase-Field Model (DPFM) Taylor-branch energy, and zero-barrier / non-nucleation monotonicity theorems. |
| [`SupersonicObstruction.lean`](Papers/arxiv_2111_11648/SupersonicObstruction.lean) | Section 5 (``) | Large-strain energy inversion ($\frac{1}{2}E_2\varepsilon^2 + \Delta\Psi < \frac{1}{2}E_1\varepsilon^2$ for large $|\varepsilon|$), constant-phase strain-jump acoustic wave witness, unregularized traveling-wave first integral $(\rho\dot{s}^2 - E(\Phi))U' = C$, sonic-crossing existence, and strain-blowup / triviality obstruction for supersonic SPFM and DPFM waves. |
| [`AugmentedPhaseField.lean`](Papers/arxiv_2111_11648/AugmentedPhaseField.lean) | Section 6 (``) | Augmented driving force $G(\varepsilon, \phi) = G_0(H_l(\varepsilon - \bar{\varepsilon}_m) - H_l(\phi - \frac{1}{2}))$ and quadrant sign structure, viscous-regularized momentum balance $\rho \partial_{tt} u = \partial_x \sigma + \nu \rho \partial_{xxt} u$, resolution of the sonic-crossing singularity, necessity of both mechanisms, traveling-wave systems, and coupled squared residuals. |
| [`EnergyCorrespondence.lean`](Papers/arxiv_2111_11648/EnergyCorrespondence.lean) | Appendix A (``) & Section 1 | Classical elasticity Maxwell stress $\sigma_M = \sqrt{2\Delta\Psi / (1/E_2 - 1/E_1)}$ and equivalence with vanishing driving force, SPFM sharp-interface Maxwell correspondence and finite-$\Theta$ shift, DPFM stress-independent Maxwell flatness, and Section 1 model double-well landscape $\mathring{W}(\varepsilon, \phi)$. |
| [`../arxiv-2111.11648.lean`](Papers/arxiv_2111_11648/) | Root export | Root module importing all eight formalization modules. |

## Building

```bash
lake build
```
