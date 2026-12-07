# Influence of Low Frequency Modes on Dynamical Concertedness in Double Proton Transfer Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Priyanka Pandey, Shibabrat Naik, and Srihari Keshavamurthy, *"Influence of low frequency modes on dynamical concertedness in double proton transfer dynamics"* (`arXiv:2108.02398v1`, DOI [`10.1016/j.cnsns.2022.106326`](https://doi.org/10.1016/j.cnsns.2022.106326)).

All formal definitions, lemmas, and theorems in `Papers.arxiv_2108_02398` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero additional axioms.

## Formalization Notes

All items below refer to the compiled LaTeX source `manuscript.tex` (`arXiv:2108.02398v1`, Priyanka Pandey, Shibabrat Naik, and Srihari Keshavamurthy, *"Influence of low frequency modes on dynamical concertedness in double proton transfer dynamics"*). The formalization is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Asymmetric-Mass Kinetic Energy Sign and Mass-Scaling Prefactor (Appendix A, Eqs. (A.11) and (A.14))

- **Source location**: `manuscript.tex`, Appendix A, Eqs. (A.11) and (A.14).
- **Source formulation**: Under the normal-mode coordinate change $(x_1, x_2) = (x_s + x_a, x_s - x_a)$ with $M = m_1 + m_2$ and $\delta m = m_1 - m_2$, the unscaled 2D Hamiltonian in Eq. (A.11) writes the kinetic energy as
  $$\frac{1}{2M}(p_s^2 + p_a^2) + \left(\frac{\delta m}{M^2}\right) p_s p_a$$
  (and Eq. (A.14) after $X_{s,a} = \sqrt{M} x_{s,a}$ writes $\frac{1}{2}(P_s^2 + P_a^2) + (\delta m / M) P_s P_a$).
- **Note**: For the canonical conjugate momenta $p_s = p_1 + p_2$, $p_a = p_1 - p_2$ (equivalently $p_1 = (p_s + p_a)/2$, $p_2 = (p_s - p_a)/2$), expanding $p_1^2 / (2 m_1) + p_2^2 / (2 m_2)$ yields
  $$\frac{M(p_s^2 + p_a^2)}{8 m_1 m_2} - \frac{\delta m\, p_s p_a}{4 m_1 m_2}.$$
  This agrees with Eq. (A.11) when $m_1 = m_2$ ($\delta m = 0$, $M^2 = 4 m_1 m_2$), which is the symmetric-mass regime used throughout the dynamical study of the paper (`ham2D_eq_localHam2D`), but differs in both the diagonal prefactor ($M/(8 m_1 m_2)$ vs $1/(2M)$) and the cross-term sign/prefactor ($-\delta m/(4 m_1 m_2)$ vs $+\delta m / M^2$) whenever $m_1 \neq m_2$.
- **Lean repair and counterexample witness** (`Papers/arxiv_2108_02398/HamiltonianModel.lean`):
  - Exact identity proved in `kinetic2D_local_eq`.
  - Concrete proton–deuteron witness ($m_1 = 1$, $m_2 = 2$, $p_s = 1$, $p_a = 0$) proved in `kinetic2D_erratum_witness`: exact kinetic energy evaluates to $3/16$, whereas Eq. (A.11) evaluates to $1/6$.

### 2. Extraneous $1/M^2$ Factor in Index-1 Saddle Energy $H^\ddagger$ (Appendix B, Eq. (B.3))

- **Source location**: `manuscript.tex`, Appendix B, Eq. (B.3).
- **Source formulation**: Equation (B.3) prints the index-1 saddle energy as
  $$H^\ddagger = \frac{1}{M^2 (\bar{R}^2 - \bar{\alpha}_a \bar{\alpha}_s)} \left[ \bar{R}^2 \bar{\alpha}_s (\Delta X_s)^4 + \bar{R}^2 \bar{\alpha}_a (\Delta X_a)^4 - 2 \bar{R} (\Delta X_s \Delta X_a)^2 \bar{\alpha}_s \bar{\alpha}_a \right] + \mathcal{U}(G, D).$$
- **Note**: Because the parameters $\bar{\alpha}_s, \bar{\alpha}_a, \bar{R} \propto 1/M^2$ and $(\Delta X_{s,a})^2 \propto M$ are already expressed in mass-weighted coordinates, substituting $(X_s^\ddagger, X_a^\ddagger, Y^\ddagger)$ directly into `ham3D` omits the outer factor $1/M^2$ from the denominator. Evaluating the exact expression without that outer $1/M^2$ simplifies independently of $M$ to
  $$H^\ddagger = \frac{1 + D + 2 G^2}{2(1 + D)}.$$
  Whenever $M \neq 1$, Eq. (B.3) scales the bracket by $1/M^2$ rather than $1$. At the paper's benchmark value $M = 2$, this scales the bracket by $1/4$ and produces a value below the global minima rather than between $H(I_{1,2})$ and $E_s = 1$; conversely, for $0 < M < 1$ (e.g., $M = 1/2$), it scales the positive bracket upward, yielding a value above $E_s = 1$.
- **Lean repair and counterexample witness** (`Papers/arxiv_2108_02398/EquilibriaClassification.lean`):
  - Corrected closed-form evaluation proved in `ham3D_index1Saddle` and `ham3D_index1Saddle_eq`.
  - Disproof witness at `benchmarkParameters` ($M = 2, G = 0.2, D = 0.15$) proved in `index1SaddleEnergy_ne_erratum`: the true energy at `(index1Saddle benchmarkParameters 1 1)` is `123 / 230`, whereas Eq. (B.3) evaluates to `-14883 / 15640`.

### 3. Exact Parameter Domain for Nine Real Critical Points (Section 2 and Appendix B, Eq. (B.2))

- **Source location**: `manuscript.tex`, Section 2 and Appendix B, Eq. (B.2).
- **Source formulation**: Section 2 states that choosing $0 < G < 1/2$ and $|D| < 2G$ yields a total of nine critical points (four minima, four index-1 saddles, and one index-2 saddle).
- **Note**: From Eq. (B.2), $(X_s^\ddagger)^2 = \frac{M (1 + D - 2G)}{4(1 + D)}$. Under $0 < G < 1/2$ and $|D| < 2G$, one has $1 + D > 0$, so $(X_s^\ddagger)^2 > 0$ holds if and only if $2G - 1 < D$. When $0 < G \le 1/4$, $|D| < 2G$ automatically ensures $2G - 1 < D$ (`DptParameters.IsAdmissible.twoG_sub_one_lt_D_of_G_le_quarter`), including the paper's benchmark $G = 0.2, D = 0.15$. However, for $1/4 < G < 1/2$ and $-2G < D \le 2G - 1$, one has $1 + D - 2G \le 0$, so no real index-1 saddles exist and the system has only five equilibria (on the axes $X_s = 0$ or $X_a = 0$). The same condition $2G - 1 < D$ is also required for the `C-C-C` linear stability of the intermediate minima $I_1, I_2$ (`intermediateMin_ccc_stability` in `Papers/arxiv_2108_02398/WellStability.lean`).
- **Lean repair and counterexample witness** (`Papers/arxiv_2108_02398/EquilibriaClassification.lean`):
  - Full nine-equilibrium classification proved under the exact hypothesis `2 * p.G - 1 < p.D` in `isEquilibrium_iff_nineEquilibria` and `nineEquilibria_pairwise_ne`.
  - Concrete counterexample within the paper's stated admissibility region ($m_1 = m_2 = 1$, $G = 2/5$, $D = -7/10$, where $0 < G < 1/2$ and $|D| < 2G$ both hold while $1 + D - 2G = -1/2 < 0$) proved in `no_index1Saddle_when_D_le_twoG_sub_one` (with the universal five-equilibrium characterization for $D \le 2G - 1$ proved in `isEquilibrium_iff_fiveEquilibria_of_D_le_twoG_sub_one`).

## Source & Attribution

- **Title**: *Influence of low frequency modes on dynamical concertedness in double proton transfer dynamics*
- **Author(s)**: Priyanka Pandey, Shibabrat Naik, Srihari Keshavamurthy
- **Copyright**: Copyright © 2021 Priyanka Pandey, Shibabrat Naik, Srihari Keshavamurthy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.02398 (`arXiv:2108.02398v1`); DOI: https://doi.org/10.1016/j.cnsns.2022.106326; arXiv physics.chem-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized analytical content**:
  - **1D, 2D, and 3D DPT Hamiltonians (Section 2, Eqs. (1)–(7); Appendix A, Eqs. (A.1)–(A.15))**: dimensionless 1D double-well rescaling (`scaledHam1D_eq_rescaled`), 2D normal-mode and mass-weighted coordinate transformations (`potential2D_eq_localPotential2D`, `kinetic2D_local_eq`, `ham2D_eq_localHam2D`), `a_g`-symmetry transverse coupling (`symmetryCouplingPot`, `ham3D`), reflection symmetries, adiabatic-sheet reduction, and uncoupled reduction.
  - **Symplectic Vector Field & Energy Conservation (Appendix B, Eq. (B.1))**: 6D Hamiltonian equations (`vectorField3D`), identification with `TauCeti.stdSymplecticForm.hamiltonianVectorField` for symmetric masses, and energy conservation (`ham3DGeneralMass_eq_const_of_hasDerivAt`, `ham3D_eq_const_of_hasDerivAt`).
  - **Nine Equilibria & Morse Index Classification (Section 2, Table 1; Appendix B, Eqs. (B.2)–(B.3))**: complete classification of all nine equilibria (`isEquilibrium_iff_nineEquilibria`), pairwise distinctness, exact closed-form energies and ordering, exact boundary characterization for $D \le 2G - 1$ (`isEquilibrium_iff_fiveEquilibria_of_D_le_twoG_sub_one`, `no_index1Saddle_when_D_le_twoG_sub_one`), and canonical `TauCeti.morseIndex` values (`2` at the index-2 saddle, `1` at the four index-1 saddles, `0` at `R, P, I₁, I₂`).
  - **Linear Stability & Parameter Invariances (Sections 3.2–3.4; Appendix B, Eqs. (B.4)–(B.11) and Fig. 10)**: exact Fréchet derivative `hasFDerivAt_vectorField3D`, `S-S-C` stability with `(λ, λ')`-invariance at the index-2 saddle (`index2Saddle_ssc_stability`), `C-C-C` stability and `λ'`-/`λ`-invariance at `R, P` and `I₁, I₂`, `S-C-C` spectral classification at the four index-1 saddles, benchmark frequencies (`benchmark_index2Saddle_frequencies`, `benchmark_reactantMin_frequencies`), and Footnote 1 harmonic degeneracy (`footnote1_harmonic_degeneracy_iff`, `benchmark_footnote1_degeneracy_ratio`).
  - **Phase-Space Regions, Poincaré Section, & Global Flow (Section 3.1; Section 3.4, Eq. (8); Appendix C, Eq. (C.1))**: configuration-space boxes with topological closedness and pairwise disjointness, 5D `energyShell`, 2D Poincaré section `Σ_{X_s P_s}^+` bridged to `PaperLib.Dynamics.Flow.PoincareSection` (`mem_poincareSectionPlus_iff_isPosTransverseTo`, `poincareSectionPlus_crossing`), initial index-2 saddle ensemble, sublevel compactness (`isCompact_ham3DVec_sublevel`), and global two-sided existence and uniqueness (`existsUnique_global_vectorField3D`, `existsUnique_trajectory_of_inSaddleEnsemble`, `existsUnique_trajectory_of_poincareSectionPlus`) via `PaperLib.Analysis.ODE.AutonomousFlow`.
  - **Delay Time, Dynamical Concertedness, & Lagrangian Descriptors (Sections 3.1–3.4; Appendix C, Eqs. (C.1)–(C.4))**: reactivity, entry times `t_I, t_P`, delay time `Δτ`, concerted fractions, topological well-definedness (`0 < delayTime p γ` for continuous non-pure-concerted trajectories from the saddle box), explicit piecewise-linear continuous kinematic benchmark witnesses (`benchmark_concertedFraction_witness`, satisfying continuity and `InSaddleEnsemble` at `t = 0` without solving Hamilton's equations), general $p$-norm Lagrangian descriptors (`forwardLD`, `backwardLD`, `lagrangianDescriptor`), additivity, monotonicity, shift invariance, equilibrium minimization vs strict off-equilibrium positivity, time-reversal duality, and exact invariant `(Y, P_y)` center-manifold orbits.
- **Computational / simulation scope boundary**: Numerical ODE integration of $10^4$-trajectory ensembles, empirical delay-time histograms $P(\Delta\tau)$, numerical curves $f_{\mathrm{conc}}(\lambda, \lambda', \omega_Y)$, and 2D contour/slice plots in Sections 3.1–3.4 and Figs. 4–11 are computational simulation experiments and are not executed numerically inside Lean; the formalization verifies all analytical equations, stability spectra, invariance mechanisms, phase-space definitions, global trajectory existence/uniqueness, and delay-time/LD properties underlying those computations.

## Module Architecture

| Module | Purpose | Source Sections |
|:--- |:--- |:--- |
| [`Papers.arxiv_2108_02398`](Papers/arxiv_2108_02398/) | Package directory (`namespace Papers.arxiv_2108_02398`) | All |
| [`HamiltonianModel`](Papers/arxiv_2108_02398/HamiltonianModel.lean) | 1D/2D/3D DPT Hamiltonians, scaling, coordinate equivalences | Sec. 2, App. A |
| [`VectorFieldAndEnergy`](Papers/arxiv_2108_02398/VectorFieldAndEnergy.lean) | Vector field, `TauCeti.stdSymplecticForm` bridge, energy conservation | Sec. 2, App. B |
| [`EquilibriaClassification`](Papers/arxiv_2108_02398/EquilibriaClassification.lean) | Nine equilibria, exact energies, ordering, boundary analysis | Sec. 2, Table 1, App. B |
| [`LinearStability`](Papers/arxiv_2108_02398/LinearStability.lean) | $6 \times 6$ Jacobian, block charpolys, index-2 saddle `S-S-C` & `(λ, λ')`-invariance | Sec. 3.3–3.4, App. B |
| [`WellStability`](Papers/arxiv_2108_02398/WellStability.lean) | `C-C-C` stability, `λ'`/`λ`-invariance, Footnote 1 harmonic degeneracy | Sec. 3.2–3.4, App. B (Fig. 10) |
| [`Index1SaddleStability`](Papers/arxiv_2108_02398/Index1SaddleStability.lean) | Hessian eigenvalues, index-1 `S-C-C` spectrum, `TauCeti.morseIndex` | Sec. 2, Table 1, App. B |
| [`PhaseSpaceRegions`](Papers/arxiv_2108_02398/PhaseSpaceRegions.lean) | Boxes, energy shell, `PoincareSection` transversality, saddle ensemble | Sec. 3.1, Sec. 3.4 (Eq. (8)) |
| [`HamiltonianFlow`](Papers/arxiv_2108_02398/HamiltonianFlow.lean) | Energy-sublevel compactness, global two-sided flow existence & uniqueness | Sec. 2, Sec. 3.1, Sec. 3.4, App. C |
| [`ConcertednessAndDelayTime`](Papers/arxiv_2108_02398/ConcertednessAndDelayTime.lean) | Reactivity, `t_I, t_P`, `Δτ`, topological well-definedness, witnesses | Sec. 3.1–3.3 |
| [`LagrangianDescriptor`](Papers/arxiv_2108_02398/LagrangianDescriptor.lean) | $p$-norm LD theory, time-reversal duality, `(Y, P_y)` center-manifold orbit | Sec. 3.4, App. C |
