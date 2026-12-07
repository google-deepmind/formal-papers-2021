# Formalization of `arXiv:2109.01901v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Siu A. Chin and Durward Cator, *"The anatomy of Boris type solvers and the Lie operator formalism for deriving large time-step magnetic field integrators"*, `arXiv:2109.01901v2`.

## Formalization Notes

Source: Siu A. Chin and Durward Cator, *"The anatomy of Boris type solvers and the Lie operator formalism for deriving large time-step magnetic field integrators"*, `arXiv:2109.01901v2` (`ManyborRevisedFinal.tex`).

### 1. Missing Gyrofrequency Factor $\omega(\mathbf{r})$ in Eq. (2.23)

- **Source location**: `ManyborRevisedFinal.tex`, Section 2, lines 415–416, Eq. (2.23):
  $$V_B \mathbf{v} = \mathcal{C}\mathbf{v} \quad \text{and} \quad (V_B)^n \mathbf{v} = \mathcal{C}^n \mathbf{v}.$$
- **Note**: Earlier in Section 2, Eq. (2.5) (line 236) defines the magnetic Lie differential operator as
  $$V_B = \omega(\mathbf{r})(\hat{\mathbf{B}}(\mathbf{r}) \times \mathbf{v}) \cdot \frac{\partial}{\partial \mathbf{v}},$$
  and line 399 defines the cross-product operator $\mathcal{C} = (\hat{\mathbf{B}}(\mathbf{r}) \times \cdot)$. Differentiating the velocity coordinates yields
  $$(V_B v_i)(\mathbf{r}, \mathbf{v}) = \omega(\mathbf{r})(\mathcal{C}\mathbf{v})_i \quad \text{and} \quad ((V_B)^n v_i)(\mathbf{r}, \mathbf{v}) = \omega(\mathbf{r})^n (\mathcal{C}^n \mathbf{v})_i,$$
  so Eq. (2.23) omits the scalar gyrofrequency factor $\omega(\mathbf{r})$ (and $\omega(\mathbf{r})^n$ in the $n$-th iterate). Note that Eq. (2.22) immediately preceding Eq. (2.23) uses $\exp(\Delta t\,\omega\,\mathcal{C})\mathbf{v} = \exp(\theta\,\mathcal{C})\mathbf{v}$ with $\theta = \omega(\mathbf{r})\Delta t$, which already includes $\omega(\mathbf{r})$.
- **Formalized repair and counterexamples**:
  - Amended identities: `Papers.arxiv_2109_01901.lieVB_coord` and `Papers.arxiv_2109_01901.lieVB_iterate_coord` in `Papers/arxiv_2109_01901/LieOperator.lean`.
  - Compiling counterexamples on a unit magnetic axis $\hat{\mathbf{B}}(\mathbf{r}) = \hat{\mathbf{z}}$, gyrofrequency $\omega(\mathbf{r}) = 2$, and velocity $\mathbf{v} = (1, 0, 0)$: `Papers.arxiv_2109_01901.lieVB_coord_ne_cross3_counterexample` ($2 \neq 1$) and `Papers.arxiv_2109_01901.lieVB_iterate_coord_ne_cross3_counterexample` ($-4 \neq -1$) in `Papers/arxiv_2109_01901/ErrataAndWitnesses.lean`.

## Source & Attribution

- **Title**: *The anatomy of Boris type solvers and the Lie operator formalism for deriving large time-step magnetic field integrators*
- **Author(s)**: Siu A. Chin, Durward Cator
- **Copyright**: Copyright © 2021 Siu A. Chin, Durward Cator (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.01901 (`arXiv:2109.01901v2`); DOI: https://doi.org/10.1016/j.jcp.2022.111422; arXiv physics.plasm-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical definitions, Lie-operator derivations, integrator constructions, conservation laws, gyrocenter/gyroradius error formulas, asymptotic limits, algebraic equivalences, and Appendix A exact solvers in `ManyborRevisedFinal.tex` (`arXiv:2109.01901v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Cross-Product Operator & Rodrigues Rotation (Section 2)**: Skew-symmetric cross-product operator $\mathcal{C} = \hat{\mathbf{B}} \times \cdot$, parallel/perpendicular orthogonal decomposition, $\mathcal{C}^2 \mathbf{v}_\perp = -\mathbf{v}_\perp$, $\mathcal{C}^3 = -\mathcal{C}$, Rodrigues' matrix exponential formula $\exp(\theta \mathcal{C}) = I + \sin\theta\,\mathcal{C} + (1 - \cos\theta)\,\mathcal{C}^2 \in \mathrm{SO}(3)$, and axis-angle rotation isometries $R(\hat{\mathbf{B}}, \theta) \in \mathrm{O}(3)$.
2. **Lie Differential Operators & Phase-Space Volume Preservation (Section 2)**: Lie operators $T, V_F, V_B, V_{BF}$, trajectory derivative identity $\frac{d}{dt}W = (T + V_{BF})W$, exact fixed-position ODE solutions for $\mathbf{v}_B$ and $\mathbf{v}_B + \mathbf{v}_F$, kinetic energy conservation $V_B(\|\mathbf{v}\|^2) = 0$, and exact phase-space volume preservation (both Lebesgue `MeasurePreserving` and unit Jacobian determinant `NumericalAnalysis.IsVolumePreservingMap`) for elementary and sequentially composed flows.
3. **First-Order and Leap-Frog Magnetic Solvers (Section 3)**: Boris effective angle $\theta_B(\theta) = 2\arctan(\theta/2)$ and arcsine effective angle $\theta_C(\theta) = 2\arcsin(\theta/2)$ ($|\theta| \le 2$), small-$\theta$ Taylor remainder bounds, all nine integrators (`M1A`, `M1B`, `MLF`, `B1A`, `B1B`, `BLF`, `C1A`, `C1B`, `CLF`), exact constant-field gyrocenter $(x_c, y_c)$ and gyroradius $R_g$ invariants for all $n \in \mathbb{N}$, large-$\Delta t$ gyroradius growth bounds, and the analytical parameters of the four-step square orbits, Parker–Birdsall Figs. 2–3, and radial Gaussian magnetic field benchmark.
4. **Second-Order Magnetic Solvers, `BLF` vs. `B2B`, and Appendix A (Sections 4–5 & Appendix A)**: Symmetric Strang-split integrators (`M2A`, `C2A`, `B2A`, `M2B`, `B2B`, `C2B`), exact time-reversibility, energy and volume preservation, constant-field gyrocircle invariants showing that `C2A` ($|\theta| \le 2$) and `B2B` (all $\Delta t$) lie strictly on the exact gyrocircle of radius $r_g$, the $\Delta t \to +\infty$ diameter-bouncing limit of `B2B`, the general-field operator telescope and constant-field mid-chord Pythagorean theorem distinguishing `BLF` from `B2B`, and Appendix A modified exact solvers with coefficients $g(\theta)$ and $h(\theta)$.
5. **Second-Order Electromagnetic Solvers & Three-Way Equivalence (Section 6)**: Symmetric Lie-split electromagnetic integrators `EM2A` and `EM2B`, Buneman's $\mathbf{E} \times \mathbf{B}$ drift-subtracting update and small-$\Delta t$ Taylor bound, exact $1/\omega$ singularity cancellation under $\theta_B$, Boris implicit midpoint unique solvability and Cayley / $[1/1]$ Padé form, three-way equivalence between Buneman drift subtraction, Boris implicit midpoint inversion, and Boris $\mathbf{E}$-$\mathbf{B}$ half-kick splitting, second-order discrepancy of general-angle splitting, phase-space volume preservation and exact constant-$\mathbf{E}, \mathbf{B}$ on-orbit theorem for `EB2B`, and Section 6 benchmark field configurations.

6. **Numerical Benchmark Configurations (Sections 3 & 6)**: All analytical field definitions, gyrofrequencies, drift velocities, gyroradii, and time-step calibrations stated in the text for Figs. 3–7 and 11–13 are formalized as exact theorems.

## Module Map

- `Papers/arxiv_2109_01901/CrossProduct.lean` — 3D cross-product algebra, parallel/perpendicular decomposition, Rodrigues' formula, and orthogonal rotation operators.
- `Papers/arxiv_2109_01901/LieOperator.lean` — Lie operators $T, V_F, V_B, V_{BF}$, exact fixed-position velocity updates $\mathbf{v}_B, \mathbf{v}_F$, ODE proofs, and phase-space flows.
- `Papers/arxiv_2109_01901/VolumePreservation.lean` — Lebesgue `MeasurePreserving` and Jacobian determinant $= 1$ (`NumericalAnalysis.IsVolumePreservingMap`) theorems for Lorentz flows and compositions.
- `Papers/arxiv_2109_01901/FirstOrderSolvers.lean` — Effective angles $\theta_B, \theta_C$, Taylor bounds, nine first-order and leap-frog integrators, constant-field gyrocircle invariants, and Section 3 benchmarks.
- `Papers/arxiv_2109_01901/SecondOrderSolvers.lean` — Second-order Strang-split integrators, time-reversibility, `C2A` and `B2B` on-orbit theorems, $\Delta t \to +\infty$ limit, `BLF` vs. `B2B` mid-chord theorem, and Appendix A modified solvers.
- `Papers/arxiv_2109_01901/ElectromagneticEquivalence.lean` — `EM2A`/`EM2B`, Buneman drift subtraction, $1/\omega$ cancellation, Boris implicit midpoint inversion, Cayley form, and three-way equivalence.
- `Papers/arxiv_2109_01901/ElectromagneticSolvers.lean` — Electromagnetic Boris solvers `EB1A`, `EB1B`, `EBLF`, `EB2B`, volume preservation, constant-$\mathbf{E}, \mathbf{B}$ on-orbit theorem, and Section 6 field configurations.
- `Papers/arxiv_2109_01901/ErrataAndWitnesses.lean` — Explicit counterexamples for the Eq. (2.23) statement discrepancy and joint non-vacuity checks on non-uniform electromagnetic fields.
