# Position-Dependent Mass Dirac Equation and Local Fermi Velocity (`arXiv:2107.01668`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Overview

This directory contains a complete, `0`-`sorry`, `0`-megatheorem Lean 4 formalization of Rahul
Ghosh, *"Position-dependent mass Dirac equation and local Fermi velocity"* (`arXiv:2107.01668v2`,
*J. Phys. A: Math. Theor.* **55** 015307, 2022).

The paper investigates $(1+1)$-dimensional Dirac fermions with a spatially varying local Fermi
velocity (LFV) $v_f(x)$ and pseudoscalar potential $W(x)$, establishes interval Hermiticity via
symmetric momentum ordering $\sqrt{v_f(x)}\, p_x\, \sqrt{v_f(x)}$, disentangles the upper and lower
spinor components under general variable $D_\pm(x)$ and under Mustafa's invariant
$m(x) v_f(x)^2 = m_0 v_0^2$, connects the resulting second-order equations to the von Roos
position-dependent mass (PDM) Schrödinger equation across all five standard ordering schemes with
effective mass $M(x) = v_f(x)^{-2}$, reduces the coupled system to extended supersymmetric (SUSY)
partner Schrödinger equations via a point canonical transformation (PCT), and solves five concrete
quantum models: a Lorentzian LFV free particle mapped to an infinite square well, a Morse-type
pseudoscalar potential mapped to a shifted half-line harmonic oscillator, a damped-LFV full-line
Morse potential mapped to the half-line 1D Coulomb problem (via genuine infinite-series Kummer
${}_1U_1$ and Whittaker $M$ functions), a rational CPRS oscillator potential with polynomial-Hermite
eigenstates, and its partner rational double-well potential.

### Module Structure

- [`Papers/arxiv_2107_01668.lean`](Papers/arxiv_2107_01668/): Umbrella module re-exporting all five
  thematic modules.
- [`DiracHamiltonian.lean`](Papers/arxiv_2107_01668/DiracHamiltonian.lean): Sections 2 and 3 (Eqs. (2.1)–(3.12)) — Pauli
  matrices and algebra, constant- and variable-velocity $(1+1)$D Dirac operators, integration-by-parts
  Hermiticity on compact intervals with Dirichlet spinor boundary conditions, coupled spinor
  eigenvalue equivalence, general variable-$D_\pm$ component disentanglement, Mustafa's invariant,
  SUSY intertwining factorizations, spinor lifting, and the point canonical transformation.
- [`PositionDependentMass.lean`](Papers/arxiv_2107_01668/PositionDependentMass.lean): Section 4 (Eqs. (4.1)–(4.6)) — Von
  Roos ordering triples ($\eta + \beta + \gamma = -1$), BenDaniel-Duke, Bastard, Zhu-Kroemer,
  Li-Kuhn, and Mustafa-Mazharimousavi parameterizations, interval Hermiticity, rescaled PDM
  Schrödinger decomposition and effective potentials $V_{\mathrm{eff}}(x)$, Bagchi's
  $(\sqrt{g}\,\partial_x\,\sqrt{g})^2$ operator identity, and uniqueness of the mass-velocity law
  $M(x) = v_f(x)^{-2}$.
- [`FreeAndOscillator.lean`](Papers/arxiv_2107_01668/FreeAndOscillator.lean): Sections 5.1 and 5.2 (Eqs. (5.1)–(5.8)) —
  Lorentzian-mass LFV free particle $v_f(x) = a^2 x^2 + 1$ and trigonometric PCT
  $y = \frac{1}{a}\arctan(a x)$ onto $(-\frac{\pi}{2a}, \frac{\pi}{2a})$, normalized sine/cosine
  eigenstates and boundary vanishing, physicists' Hermite polynomials $H_n(z)$ and differential
  equation, and Morse-to-shifted-half-oscillator reduction and odd-mode spectrum.
- [`CoulombModel.lean`](Papers/arxiv_2107_01668/CoulombModel.lean): Section 5.3 (Eqs. (5.9)–(5.19)) — Genuine infinite
  power series Kummer confluent hypergeometric function ${}_1U_1(a, b; z)$, global absolute
  convergence, polynomial termination at $a = -n$, term-by-term derivatives, Kummer's differential
  equation, general singular Coulomb ODE, Whittaker function $M(k, m; z)$, Morse-to-1D-Coulomb
  coordinate reduction, Loudon/SUSY partner degeneracy, and full-line PDM Dirac eigenstates.
- [`NonPolynomialPotentials.lean`](Papers/arxiv_2107_01668/NonPolynomialPotentials.lean): Section 6 (Eqs. (6.1)–(6.9)) —
  Auxiliary-function superpotential $W(x) = \zeta(x) - \frac{1}{2}v_f'(x)$, rational CPRS
  potential $V_{\mathrm{eff}}^-(x)$ and exact eigenstates $\Theta_n(x)$ for $n = 0$ and all
  $n \ge 3$, and the partner rational double-well potential $V_{\mathrm{eff}}^+(x)$ together with
  its central local maximum $V_{\mathrm{eff}}^+(0) = 264$ and symmetric off-origin local minima.

## Source & Attribution

- **Title**: *Position-dependent mass Dirac equation and local Fermi velocity*
- **Author(s)**: Rahul Ghosh
- **Copyright**: Copyright © 2021 Rahul Ghosh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.01668 (`arXiv:2107.01668v2`); DOI: https://doi.org/10.1088/1751-8121/ac3ce0; Published in J. Phys. A: Math. Theor. 55 015307 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results & Source Correspondence

| Source Reference (`main.tex`) | Mathematical Content | Lean 4 Declarations |
| :--- | :--- | :--- |
| Section 2, Eq. (2.1) (``) | Constant Fermi velocity $(1+1)$D Dirac operator $H = v_f \sigma_x p_x + \sigma_y W(x) + \sigma_z m v_f^2$ | `Spinor`, `constVelocityDiracOp`, `diracHamiltonianOp_const_eq` |
| Section 2, Eq. (2.2) | Pauli matrices $\sigma_x, \sigma_y, \sigma_z$, Hermiticity, involutivity, and anticommutation | `pauliX`, `pauliY`, `pauliZ`, `pauli_hermitian_and_involutive`, `pauli_anticomm_and_comm` |
| Section 3, Eq. (3.1) (``) | Hermitian spatially varying LFV Dirac operator with $V(x) = 0$: $\sqrt{v_f}(\sigma_x p_x)\sqrt{v_f} + \sigma_y W + \sigma_z m(x)v_f(x)^2$ | `modulatedMomentumOp`, `modulatedMomentumOp_expanded`, `diracHamiltonianV0Op` |
| Section 3, Eq. (3.2) (``) & Hermiticity | Full LFV Dirac Hamiltonian adding scalar potential $I\, V(x)$ and formal self-adjointness on $[a, b]$ | `diracHamiltonianOp`, `spinorInner`, `modulatedMomentumOp_hermitian_on_interval`, `diracHamiltonianOp_hermitian_on_interval` |
| Section 3, Eqs. (3.3)–(3.5) | Eigenvalue system $H \Psi = E \Psi$, shifted gaps $D_\pm(x) = E - V(x) \pm m(x)v_f(x)^2$, and coupled first-order spinor equations | `diracShiftedPlus`, `diracShiftedMinus`, `intertwiningPlus`, `intertwiningMinus`, `IsDiracEigenstate`, `isDiracEigenstate_iff_coupledSystem` |
| Section 3, Eqs. (3.6)–(3.7) | General variable-$D_\pm(x)$ second-order disentanglement of $\psi_+(x)$ and $\psi_-(x)$ | `upperComponent_disentangled_general`, `lowerComponent_disentangled_general` |
| Section 3, line 146 | Mustafa's invariant $m(x) v_f(x)^2 = m_0 v_0^2$ and spatially varying mass-velocity witness | `MustafaInvariant`, `mustafaInvariant_inverseSquareMass`, `mustafaInvariant_quadraticVelocity` |
| Section 3, Eqs. (3.8)–(3.9) (``, ``) | Uncoupled second-order PDM Dirac operators, SUSY factorizations $\mathcal{L}_\mp \mathcal{L}_\pm$, intertwining, and converse spinor lift | `pdmDiracUpperOp`, `pdmDiracLowerOp`, `pdmDiracUpperRealOp`, `pdmDiracLowerRealOp`, `intertwiningMinus_comp_intertwiningPlus`, `intertwiningPlus_comp_intertwiningMinus`, `intertwiningPlus_pdmDiracUpper`, `intertwiningMinus_pdmDiracLower`, `diracEigenstate_uncoupled_equations`, `isDiracEigenstate_of_upper_pdm`, `isDiracEigenstate_quadraticVelocity` |
| Section 3, Eqs. (3.10)–(3.12) (``) | Point canonical transformation $\psi_\pm(x) = v_f(x)^{-1/2}\Phi_\pm(y(x))$, $y(x) = \int^x \frac{dz}{v_f(z)}$, and extended SUSY partner potentials $V_\pm = W^2 \pm v_f W'$ | `pctWavefunction`, `pctCoordinateIntegral`, `deriv_pctCoordinateIntegral`, `extendedSusyPartnerPlus`, `extendedSusyPartnerMinus`, `pdmDiracUpperRealOp_pctWavefunction`, `pdmDiracLowerRealOp_pctWavefunction`, `pctWavefunction_eigenEq_iff` |
| Section 4, Eqs. (4.1)–(4.2) (``) | Von Roos Hermitian PDM kinetic operator, ordering balance $\eta + \beta + \gamma = -1$, and all five standard ordering schemes | `VonRoosParams`, `VonRoosParams.IsBalanced`, `benDanielDukeParams`, `bastardParams`, `zhuKroemerParams`, `liKuhnParams`, `mustafaMazharimousaviParams`, `canonicalVonRoosParams_balanced`, `vonRoosKineticOp`, `vonRoosKineticOp_hermitian_on_interval`, `vonRoos_printed_double_hbar_discrepancy` |
| Section 4, Eqs. (4.3)–(4.4) (``) | Rescaled PDM Schrödinger operator ($m_0 = \hbar = 1$, $M = m/m_0$) and ordering-induced effective potential $V_{\mathrm{eff}}(x)$ across BDD and other schemes | `vonRoosRescaledKineticOp`, `pdmSchrodingerOp`, `vonRoosEffectivePotential`, `vonRoosRescaledKineticOp_add_potential_eq_pdmSchrodingerOp`, `benDanielDuke_effectivePotential_eq`, `otherSchemes_effectivePotential_formulas` |
| Section 4, Eq. (4.5) | Inverse-square mass parametrization $M(x) = g(x)^{-2}$, $(\sqrt{g}\,\partial_x\,\sqrt{g})^2$ operator form, and Mustafa-Mazharimousavi exact cancellation | `sqrtDerivSqOp`, `pdmKinetic_invSq_eq_sqrtDerivSqOp_add_ordering`, `bagchiForm_repaired_eq`, `bagchiForm_unshifted_discrepancy`, `mustafaMazharimousavi_invSq_eq_sqrtDerivSqOp` |
| Section 4, Eq. (4.6) (``) | Exact mass-velocity identification $M(x) = v_f(x)^{-2}$ equating the uncoupled PDM Dirac and PDM Schrödinger operators, plus uniqueness | `inverseVelocitySqMass`, `pdmDirac_eq_pdmSchrodinger_inverseVelocitySq`, `pdmKinetic_eq_diracKinetic_iff_inverseVelocitySq` |
| Section 5.1, Eqs. (5.1)–(5.5) | Quadratic LFV $v_f(x) = a^2 x^2 + 1$, trigonometric PCT $y = \frac{1}{a}\arctan(a x)$ onto $(-\frac{\pi}{2a}, \frac{\pi}{2a})$, quantized well modes $\Phi_n(y)$, boundary vanishing, $L^2$ normalization, and $x$-space eigenstates | `freeParticleVelocity`, `freeParticleSuperpotential`, `freeParticle_susyPartnerPotentials`, `freeParticleCoord`, `hasDerivAt_freeParticleCoord`, `freeParticleCoord_bijOn`, `freeParticleWellMode`, `freeParticleEnergySq`, `freeParticleWavefunction`, `freeParticle_printed_helmholtz_discrepancy`, `freeParticleWellMode_schrodinger_eq`, `freeParticleWellMode_boundary_zero`, `freeParticleWellMode_norm_sq_eq_one`, `freeParticleWavefunction_eq_pctWavefunction`, `freeParticleWavefunction_pdmDirac_eq` |
| Section 5.2, Eqs. (5.6)–(5.8) | Damped LFV $v_f(x) = v_0 e^{-\alpha x}$ and $W(x) = a e^{\alpha x} + b$, Morse partner potentials, half-line coordinate $y = \frac{1}{v_0 \alpha}e^{\alpha x}$, physicists' Hermite polynomials $H_n$, and odd-index half-oscillator eigenstates | `hermitePhysPoly`, `hermitePhys`, `hermitePhys_eq_mathlib_hermite`, `hermitePhys_deriv_and_ode`, `hermitePhys_zero_of_odd`, `hermiteGaussianMode_ode`, `dampedFermiVelocity`, `oscillatorSuperpotential`, `oscillator_morsePartnerPotentials`, `halfLineExpCoord`, `halfLineExpCoord_bijOn_Ioi`, `shiftedHalfOscillator_potentials_eq`, `shiftedOscillator_printed_scale_discrepancy`, `shiftedOscillatorEigenmode`, `shiftedOscillatorEigenmode_schrodinger_eq`, `shiftedOscillator_pdmDirac_eq` |
| Section 5.3, Eqs. (5.9)–(5.19) (``, ``, ``, ``) | Proportional superpotential $W(x) = a e^{-\alpha x} - b$, full-line Morse to half-line 1D Coulomb reduction, infinite-series Kummer ${}_1U_1$ and Whittaker $M$ functions, Loudon two-fold degeneracy, damping region, and PDM Dirac eigenstates | `kummerCoeff`, `summable_kummerTerm`, `confluentHypergeom`, `confluentHypergeom_neg_natCast`, `hasDerivAt_confluentHypergeom`, `confluentHypergeom_ode`, `singularCoulombMode`, `singularCoulomb_indicial_roots`, `singularCoulombMode_ode`, `whittakerM`, `whittakerM_eq_singularCoulombMode`, `coulombMorseSuperpotential`, `coulomb_morsePartnerPotentials`, `coulombHalfLinePlus`, `coulombHalfLineMinus`, `coulomb_potentials_match`, `coulombEnergySqPlus`, `coulombEnergySqMinus`, `coulomb_partner_degeneracy`, `coulombUpper_positive_root_quantization`, `coulombUpper_positive_root_subhalf_discrepancy`, `coulomb_damping_region_pos`, `coulombUpperWhittakerFormula`, `coulombLowerKummerFormula`, `coulombUpperWhittaker_schrodinger_eq`, `coulombLowerKummer_schrodinger_eq`, `coulomb_pdmDirac_eigenstates` |
| Section 6, Eqs. (6.1)–(6.9) (``) | Auxiliary-function superpotential $W(x) = \zeta(x) - \frac{1}{2}v_f'(x)$, rational LFV $v_f(x) = \frac{8}{2x^2 + 1}$ with $\zeta(x) = x$, CPRS potential $V_{\mathrm{eff}}^-(x)$ and eigenstates $\Theta_n(x)$ ($n = 0$ and $n \ge 3$), and partner rational double-well potential $V_{\mathrm{eff}}^+(x)$ | `effectivePotentialPlus`, `effectivePotentialMinus`, `auxSuperpotential`, `effectivePotentials_auxSuperpotential_eq`, `cprsFermiVelocity`, `cprsAuxFunction`, `cprsPotential`, `effectivePotentialMinus_cprs_eq`, `cprsEigenvalue`, `cprsPolyInt`, `cprsPolynomial`, `cprsPolynomial_formula`, `cprsPolyInt_ode`, `cprsWavefunction`, `cprsWavefunction_schrodinger_eq`, `doubleWellPotential`, `effectivePotentialPlus_cprs_eq_doubleWell`, `doubleWellPotential_profile_properties`, `doubleWell_prose_minimum_discrepancy` |

## Formalization Notes

Every mathematical operator, Hermiticity identity, differential equation, coordinate transformation,
infinite power series, and solvable potential model in `main.tex` is
formalized over real/complex functions and derivatives without `sorry` or custom axioms. Where the
preprint contains minor typographic sign, scale, or numerical-remark discrepancies, we compile both
an explicit witness theorem for the printed expression and the exact mathematical theorem matching
the surrounding derivation.

### Double Factor of $\hbar^2$ in the Printed von Roos Kinetic Operator (`main.tex:180`, Eq. (4.1))

Equation (4.1) (`main.tex:180`) writes
$\hat{T} = -\frac{\hbar^2}{4}(\mu^\eta p \mu^\beta p \mu^\gamma + \mu^\gamma p \mu^\beta p \mu^\eta)$
with $p = -i\hbar \partial_x$. Because $(-i\hbar)^2 = -\hbar^2$ already supplies the factor
$-\hbar^2$, literal substitution of $p = -i\hbar \partial_x$ into $-\frac{\hbar^2}{4}(\cdots)$
produces $+\frac{\hbar^4}{4}\partial_x^2$ at unit mass (`vonRoos_printed_double_hbar_discrepancy`
in `PositionDependentMass.lean`). Using the standard von Roos prefactor $+\frac{1}{4}$ with
$p = -i\hbar \partial_x$ (equivalently $-\frac{\hbar^2}{4}$ with dimensionless derivative
$p = \partial_x$, formalized as `vonRoosKineticOp`) is formally self-adjoint on $[a, b]$
(`vonRoosKineticOp_hermitian_on_interval`) and reproduces Eqs. (4.3)–(4.4) upon setting
$m_0 = \hbar = 1$ (`vonRoosRescaledKineticOp_add_potential_eq_pdmSchrodingerOp`).

### Ordering Shift in Bagchi's Square-Root Kinetic Representation (`main.tex:202`, Eq. (4.5))

Under $M(x) = g(x)^{-2}$, expanding $-(\sqrt{g}\,\partial_x\,\sqrt{g})^2 \phi$ yields
$-\partial_x(g^2 \partial_x \phi) - (\frac{1}{4}(g')^2 + \frac{1}{2}g g'')\phi$
(`pdmKinetic_invSq_eq_sqrtDerivSqOp_add_ordering`). Writing $-(\sqrt{g}\,\partial_x\,\sqrt{g})^2 \phi + V_{\mathrm{eff}}(x)\phi$
in Eq. (4.5) (`main.tex:202`) with the unshifted BenDaniel-Duke
$V_{\mathrm{eff}}$ drops the ordering term $+(\frac{1}{4}(g')^2 + \frac{1}{2}g g'')\phi$, as
witnessed on $g(x) = x^2 + 1$, $\phi(x) = 1$ (at $x = 0$) in `bagchiForm_unshifted_discrepancy`. Including the
shift restores exact equality with Eq. (4.3) (`bagchiForm_repaired_eq`), while under the
Mustafa-Mazharimousavi ordering ($\eta = \gamma = -1/4, \beta = -1/2$) the ordering potential cancels
this shift identically so the total kinetic term equals $-(\sqrt{g}\,\partial_x\,\sqrt{g})^2 \phi$
without extra potential terms (`mustafaMazharimousavi_invSq_eq_sqrtDerivSqOp`).

### Helmholtz Sign Typo in the Free-Particle Square-Well Equation (`main.tex:222`, Eq. (5.2))

Equation (5.2) (`main.tex:222`) prints
$-\frac{d^2\Phi_\pm}{dy^2} + k^2 \Phi_\pm = 0$ where $k^2 = E^2 - m_0^2 v_0^4 - \omega_0^2 > 0$.
Trigonometric well modes (Eq. (5.3)) have $-\Phi_n''(y) = k_n^2 \Phi_n(y)$, so $-\Phi_n'' + k_n^2 \Phi_n = 2 k_n^2 \Phi_n \neq 0$
(`freeParticle_printed_helmholtz_discrepancy` in `FreeAndOscillator.lean`), whereas direct
substitution of $W(x) = \omega_0$ into Eq. (3.12) gives the oscillatory Helmholtz equation
$-\Phi_n''(y) - k_n^2 \Phi_n(y) = 0$ (`freeParticleWellMode_schrodinger_eq` and
`freeParticleWavefunction_pdmDirac_eq`).

### Kinetic Unit Convention and Oscillator Scale $y_0$ in Section 5.2 (`main.tex:261`, Eq. (5.8))

In Section 5.2, Eq. (5.7) (`main.tex:256`) has kinetic term
$-\frac{d^2}{dy^2}$ (prefactor $1$ rather than $\frac{1}{2}$) and potential
$\frac{1}{2}\omega^2 y^2 \pm \frac{1}{\sqrt{2}}\omega$ with $\omega = \sqrt{2}\, v_0 a \alpha$.
Matching the Hermite Gaussian ODE $-\Phi_n'' + y_0^{-4} y^2 \Phi_n = (2n + 1) y_0^{-2} \Phi_n$
(`hermiteGaussianMode_ode`) therefore requires $y_0^{-4} = \frac{1}{2}\omega^2$, i.e.
$y_0 = (\sqrt{2}/\omega)^{1/2} = (v_0 a \alpha)^{-1/2}$, and squared-energy levels
$E_{n,\pm}^2 = \sqrt{2}\,\omega(n + \frac{1}{2}) \pm \frac{1}{\sqrt{2}}\omega + m_0^2 v_0^4$,
rather than the textbook $\frac{1}{2}$-kinetic formulas $y_0 = \sqrt{2/\omega}$ and
$\omega(n + \frac{1}{2}) \pm \frac{1}{2}\omega^2$ printed in Eq. (5.8) and line 265
(`main.tex:261`). Both the discrepancy at the printed scale
(`shiftedOscillator_printed_scale_discrepancy`) and the exact half-line and $x$-space eigenvalue
theorems (`shiftedOscillatorEigenmode_schrodinger_eq`, `shiftedOscillator_pdmDirac_eq`) are
compiled in `FreeAndOscillator.lean` (along with the half-line $L^2(0, \infty)$ normalization
factor $\sqrt{2}$—giving prefactor $\sqrt{2 / (\sqrt{\pi}\, 2^n n! y_0)}$—and $y_0$ in place of
the typo $x_0$ in Eq. (5.8)).

### Indicial Root Branch for $0 < l < 1/2$ in the Upper 1D Coulomb Equation (`main.tex:296`, Eq. (5.14))

For the upper 1D Coulomb equation, $r = l(l - 1)$ gives $\sqrt{1 + 4r} = |2l - 1|$. Thus the
positive-root condition $\frac{q}{2p} + \frac{1 + \sqrt{1 + 4r}}{2} = -n$ in Eq. (5.14)
(`main.tex:296`) yields $\frac{1 + \sqrt{1 + 4r}}{2} = l$ for
$l \ge 1/2$ (`coulombUpper_positive_root_quantization`), whereas for $0 < l < 1/2$ the positive
root gives $1 - l \neq l$ while the negative root $\frac{1 - \sqrt{1 + 4r}}{2} = l$ selects the
exponent $l$ (`coulombUpper_positive_root_subhalf_discrepancy`). The Whittaker representation
$M(\frac{l}{\sqrt{1 - 4\tau^2 l^2}}, l - \frac{1}{2}; \frac{\sqrt{1 - 4\tau^2 l^2}}{l} y)$ in
Eq. (5.17) (`main.tex:310`) uses parameter $m = l - 1/2$ directly
and is verified to solve the upper Coulomb equation for every $l > 0$ and $n \in \mathbb{N}$
(`coulombUpperWhittaker_schrodinger_eq`).

### Partner Label and Double-Well Minimum Remark in Section 6 (`main.tex:365`)

In Section 6, lines 346 and 359 (`main.tex:346`) refer in prose to
$V_{\mathrm{eff}}^+$ when describing the CPRS potential displayed as $V_{\mathrm{eff}}^-$ in
Eq. (6.5) (`effectivePotentialMinus_cprs_eq`). In addition, line 365
(`main.tex:365`) reports symmetric minima of Eq. (6.9) at
$x_{\min} = \pm 0.964633$ with $V_{\mathrm{eff}}^+(x_{\min}) = 3.74132$ (consistent with plotting
$-1048 x^2 / (2x^2 + 1)^4$ rather than the exact $-2048 x^2 / (2x^2 + 1)^4$ term of Eq. (6.9)). For
the exact partner potential $V_{\mathrm{eff}}^+(x)$ derived from Eqs. (6.1) and (6.3) in Eq. (6.9)
(`effectivePotentialPlus_cprs_eq_doubleWell`), `doubleWell_prose_minimum_discrepancy` proves that
$V_{\mathrm{eff}}^+(0.964633) < 0$ and $(V_{\mathrm{eff}}^+)'(0.964633) \neq 0$, while
`doubleWellPotential_profile_properties` proves evenness, the central local maximum
$V_{\mathrm{eff}}^+(0) = 264$ (with $(V_{\mathrm{eff}}^+)'(0) = 0$, $(V_{\mathrm{eff}}^+)''(0) < 0$, and
Lean's `IsLocalMax`), and the existence of symmetric off-origin local minima
$\pm x_{\min}$ with $x_{\min} \in (3/5, 2/3)$ (with $(V_{\mathrm{eff}}^+)'(\pm x_{\min}) = 0$,
$(V_{\mathrm{eff}}^+)''(\pm x_{\min}) > 0$, Lean's `IsLocalMin`, and $V_{\mathrm{eff}}^+(x_{\min}) < -25$).
