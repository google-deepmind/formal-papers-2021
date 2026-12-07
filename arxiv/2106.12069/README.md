# Heat Transport in an Ordered Harmonic Chain in Presence of a Uniform Magnetic Field

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **Junaid Majeed Bhat, Gaëtan Cane, Cédric Bernardin, and Abhishek Dhar**, *Heat Transport in an Ordered Harmonic Chain in Presence of a Uniform Magnetic Field* (`arXiv:2106.12069`, DOI [`10.1007/s10955-021-02848-5`](https://doi.org/10.1007/s10955-021-02848-5); compiled source `ordered_JStatPV7.tex`, identical to `Resubmission without the red colors/ordered_JStatPV7.tex`).

All definitions, intermediate derivations, and theorems are formalized inside `namespace Papers.arxiv_2106_12069` and verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms, external megatheorems, or open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Heat Transport in an Ordered Harmonic Chain in Presence of a Uniform Magnetic Field*
- **Author(s)**: Junaid Majeed Bhat, Gaëtan Cane, Cédric Bernardin, Abhishek Dhar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2106.12069 (`arXiv:2106.12069v2`); DOI: https://doi.org/10.1007/s10955-021-02848-5; *Journal of Statistical Physics*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Formalized under standard Lean axioms**:
  - **Model & Langevin–NESS foundation (Section 2.1)**: symmetric-gauge Hamiltonian, Lorentz and deterministic Langevin equations of motion under both fixed (`c_n = 2`) and free (`c_n = 2 - \delta_{n,0} - \delta_{n,N-1}`) boundary conditions (including $N = 1$), Lyapunov dissipation, Kalman observability, Hurwitz stability of `driftMatrix`, unique stationary Ornstein–Uhlenbeck covariance (`steadyCovariance`), weak Gaussian NESS convergence, Gibbs equilibrium (`T_L = T_R = T`), exact spatial conservation of the steady-state heat current across left bath, every bond, and right bath, and continuity in $B$.
  - **NEGF Landauer derivation (Section 2.2)**: Fourier-space block matrix $\tilde{\mathcal{G}}^{-1}(\omega)$, Schur complement expressions for $G_1^+(\omega)$ and $G_2^+(\omega)$, Keldysh difference identity $G_1^+ - G_1^- = G_1^+ \Gamma G_1^- + G_2^+ \Gamma G_2^-$, zero-field decoupling ($G_2^+ = 0$), bridge to the imaginary-axis Hurwitz resolvent `Matrix.hurwitzResolvent` via the Parseval–Plancherel identity, symmetric Cauchy principal-value evaluation of the bath power, and the Landauer heat-current integral $J_N = (T_L - T_R) \int \mathcal{T}_N(\omega)\,\mathrm{d}\omega$.
  - **Transfer matrix & temperature profile (Section 3)**: `2 × 2`-block tridiagonal matrix $\mathcal{G}^{-1}(\omega)$, unconditional invertibility for $\omega \neq 0$, `4 × 4` transfer-matrix product, Pauli unitary diagonalization, second-order recurrences $f_n^\pm$ and $g_n^\pm$, characteristic denominators $F_N^\pm(\omega)$, factorized current integral, $-\omega$ branch symmetry, local temperature weights $\Lambda_\ell \in [0, 1]$ with $(m/2)\langle \dot{x}_\ell^2 + \dot{y}_\ell^2 \rangle_{\mathrm{ss}} = T_L \Lambda_\ell + T_R (1 - \Lambda_\ell)$, palindromic reflection symmetry $\Lambda_{N-1-\ell} = 1 - \Lambda_\ell$, and midpoint value $\Lambda_\ell = 1/2$ for odd uniform chains.
  - **Uniform-field thermodynamic limit (Section 4 & Section 5)**: phonon dispersion branches $\omega^\pm(q)$, spectral gap condition $\lvert e B \rvert > \sqrt{2 m k}$, Chebyshev `Polynomial.Chebyshev.U` formulas for fixed and free boundary conditions, exponential out-of-band attenuation and dominated convergence to zero, high-frequency oscillatory trigonometric rational averaging on the two dispersion bands, full-line and interval-averaged convergence of $\mathcal{T}_N$ alongside persistent pointwise in-band oscillation, end-to-end convergence $J_N \to J_\infty$ for both boundary conditions, closed-form free-BC and zero-field Rieder–Lebowitz–Lieb–Nakazawa formulas, small-$\omega$ power laws ($\omega^{3/2}$ fixed and $\omega^{1/2}$ free for $e B \neq 0$; $\omega^2$ and $\omega^0$ for $B = 0$), positivity for $T_R < T_L$, strict monotonic decrease in $\lvert B \rvert$, $1 / B^2$ large-$\lvert B \rvert$ decay, commutativity of $B \to 0$ and $N \to \infty$, and non-vacuity witnesses on uniform and non-uniform chains.
  - **Source discrepancies**: eight minor sign, factor, index, and prose discrepancies in `ordered_JStatPV7.tex` are repaired and documented with compiling counterexample witnesses in [Formalization Notes](#formalization-notes).
- **Out-of-scope numerical artifacts**: the decimal floating-point entries of Table 1 and the plotted numerical curves in Figs. 1–4 are empirical/numerical figures rather than symbolic theorems; the underlying analytic properties at those exact parameter choices (band overlap vs. spectral gap, finite-$N$ to thermodynamic convergence, monotonicity in $B$, and odd-chain midpoint temperature $2.5$) are proved in `table1_uniform_chain_witness`, `odd_uniform_profile_midpoint_witness`, `DispersionBands.lean`, and `ThermodynamicCurrent.lean`.

## Module Architecture

- [`Papers/arxiv_2106_12069.lean`](Papers/arxiv_2106_12069/): top-level umbrella re-exporting all 10 paper modules.
- [`Defs.lean`](Papers/arxiv_2106_12069/Defs.lean): model carriers (`ChainBoundary`, `MagneticChain`, `MagneticChain.uniform`), lattice difference and stiffness operators, Ornstein–Uhlenbeck drift/noise matrices, NEGF blocks (`greenPi`, `greenK`, `greenGamma`, `tildeGInv`, `tildeG`, `greenOnePlus`, `greenTwoPlus`), `transmissionCoeff`, and `bandFreq`.
- [`SteadyState.lean`](Papers/arxiv_2106_12069/SteadyState.lean): symmetric-gauge Hamiltonian, deterministic Langevin bridge, Kalman observability (`isObservable_conservativeDrift`), Hurwitz stability (`isHurwitzStable_driftMatrix`), unique NESS covariance (`steadyCovariance`), and weak Gaussian convergence.
- [`HeatFlux.lean`](Papers/arxiv_2106_12069/HeatFlux.lean): Gibbs equilibrium covariance, time-domain heat fluxes (`steadyHeatCurrent`, `steadyRightHeatFlux`, `bondHeatCurrent`), spatial heat-current conservation, and continuity in $B$.
- [`TransferMatrix.lean`](Papers/arxiv_2106_12069/TransferMatrix.lean): site-pair block tridiagonal restructuring, unconditional invertibility (`isUnit_tildeGInv_of_ne_zero`), `4 × 4` transfer matrices, Pauli diagonalization, recurrences `recurF`/`recurG`, `charDenom`, $-\omega$ symmetries, and temperature-profile transfer relations.
- [`DispersionBands.lean`](Papers/arxiv_2106_12069/DispersionBands.lean): infinite-chain dispersion branches, spectral gap, inverse wavenumber `bandWavenumber`, `thermoTransmission`, `thermoHeatCurrent`, closed-form free-BC and zero-field RLL expressions, small-$\omega$ scalings, strict monotonicity in $\lvert B \rvert$, and $1 / B^2$ asymptotics.
- [`ChebyshevRecurrence.lean`](Papers/arxiv_2106_12069/ChebyshevRecurrence.lean): uniform-field `Polynomial.Chebyshev.U` closed forms, out-of-band exponential lower bounds, and dominated convergence outside the spectrum.
- [`NEGFCurrent.lean`](Papers/arxiv_2106_12069/NEGFCurrent.lean): Schur complement, Keldysh difference identity, Hurwitz resolvent Plancherel bridge, Landauer–NEGF current formulas, and zero-field decoupling.
- [`TemperatureProfile.lean`](Papers/arxiv_2106_12069/TemperatureProfile.lean): spectral profile `lambdaProfile`, equipartition identity `half_m_siteMeanSqVel_eq_lambdaProfile`, bounds $0 \le \Lambda_\ell \le 1$, palindromic reflection symmetry, and odd-chain midpoint `1 / 2`.
- [`ThermoLimit.lean`](Papers/arxiv_2106_12069/ThermoLimit.lean): uniform in-band trigonometric rational averaging, full-line and interval-averaged convergence of `transmissionCoeff`, and persistent pointwise oscillation.
- [`ThermodynamicCurrent.lean`](Papers/arxiv_2106_12069/ThermodynamicCurrent.lean): end-to-end convergence `tendsto_steadyHeatCurrent`, limit commutativity `steadyHeatCurrent_limit_B_zero_commute`, phase-amplitude identity, and intended-domain non-vacuity witnesses.

Upstream reusable modules used across the formalization include `PaperLib.Analysis.Matrix.TridiagonalSpectrum`, `PaperLib.Analysis.ODE.Observability`, `PaperLib.Analysis.Matrix.HurwitzLyapunov`, `PaperLib.Analysis.Matrix.HurwitzResolvent`, `PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII`, and `PaperLib.Analysis.SpecialFunctions.TrigonometricAveraging`.

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --module Papers.arxiv_2106_12069`

## Formalization Notes

This note documents eight typographical and formula discrepancies identified in the compiled source text `ordered_JStatPV7.tex` (Bhat, Cane, Bernardin, and Dhar, *Heat Transport in an Ordered Harmonic Chain in Presence of a Uniform Magnetic Field*, `arXiv:2106.12069`, DOI `10.1007/s10955-021-02848-5`), together with the repaired statements and compiling counterexample witnesses in `Papers/arxiv_2106_12069/`.

### 1. Missing `1/2` Factor in the Vector Potential and Hamiltonian (`ordered_JStatPV7.tex:176-179`, Section 2.1)

- **Compiled source statement**: Section 2.1 writes $\vec{\mathbf{A}}_n = (-B_n y_n, B_n x_n, 0)$ and minimal-coupling terms $(p_n^x + e B_n y_n)^2 + (p_n^y - e B_n x_n)^2$ inside $H$.
- **Discrepancy**: For a uniform perpendicular magnetic field $\vec{B}_n = B_n \vec{\mathbf{e}}_z$, the symmetric-gauge vector potential satisfying $\nabla \times \vec{\mathbf{A}}_n = B_n \vec{\mathbf{e}}_z$ is $\vec{\mathbf{A}}_n = \tfrac{1}{2}(-B_n y_n, B_n x_n, 0)$. Without the factor $1/2$, Hamilton's equations yield a doubled Lorentz coupling $\pm 2 e B_n$ rather than the equations of motion Eqs. (1)–(2) (`ordered_JStatPV7.tex:182-183`).
- **Counterexample & repair**: `MagneticChain.hamiltonianAsWritten_eom` and `hamiltonianAsWritten_counterexample` in [`SteadyState.lean`](Papers/arxiv_2106_12069/SteadyState.lean) verify on `MagneticChain.uniform 2 1 1 1 1 1 .fixed` that the literal expression produces $\pm 2 e B_n$ and fails Eq. (1); `MagneticChain.hamiltonian` restores the factor $1/2$ and reproduces Eqs. (1)–(2).

### 2. Sign of $[G_2^+]_{1,N}$ (`ordered_JStatPV7.tex:438`, Section 3)

- **Compiled source statement**: Line 438 displays $[G_2^+]_{1,N} = -\frac{1}{2\mathrm{i}}\bigl(\frac{1}{F_N^+} - \frac{1}{F_N^-}\bigr)$.
- **Discrepancy**: Inverting Eq. (30) and comparing with the `(1, 2)` block of $\mathcal{G}_{1,N}$ in Eq. (16) yields $+\frac{1}{2\mathrm{i}}\bigl(\frac{1}{F_N^+} - \frac{1}{F_N^-}\bigr)$ (the squared modulus $\lvert [G_2^+]_{1,N} \rvert^2$ appearing in the heat current Eq. (33) is unaffected).
- **Counterexample & repair**: `greenTwoPlus_zero_last_eq_of_ne_zero` in [`TransferMatrix.lean`](Papers/arxiv_2106_12069/TransferMatrix.lean) establishes the positive coefficient, and `greenTwoPlus_asWritten_counterexample` refutes the printed minus sign on `MagneticChain.uniform 2 1 1 1 1 1 .fixed` at $\omega = 1$.

### 3. Missing `1/2` Factor in the Local Temperature Definition (`ordered_JStatPV7.tex:452`, Section 3)

- **Compiled source statement**: Under Subsection "Temperature Profile", line 452 defines $T_\ell = m\langle \dot{x}_\ell^2(t) + \dot{y}_\ell^2(t)\rangle$ and line 454 writes $T_\ell = T_L \Lambda_\ell + T_R(1 - \Lambda_\ell)$.
- **Discrepancy**: Because each oscillator has two transverse degrees of freedom ($\dot{x}_\ell, \dot{y}_\ell$), kinetic equipartition gives $\frac{m}{2}\langle \dot{x}_\ell^2 + \dot{y}_\ell^2 \rangle_{\mathrm{ss}} = T_L \Lambda_\ell + T_R(1 - \Lambda_\ell)$ (consistent with the plotted bulk midpoint $T_\ell = 2.5 = (T_L + T_R)/2$ for $T_L = 3.5, T_R = 1.5$ in Fig. 1, `0temp.png` and `temp.png`, and with the equilibrium covariance $m\langle \dot{x}_\ell^2 + \dot{y}_\ell^2 \rangle = 2 T$ when $T_L = T_R = T$).
- **Counterexample & repair**: `half_m_siteMeanSqVel_eq_lambdaProfile` in [`TemperatureProfile.lean`](Papers/arxiv_2106_12069/TemperatureProfile.lean) establishes the identity with $m/2$, and `tempProfile_asWritten_counterexample` refutes $m\langle \dot{x}_\ell^2 + \dot{y}_\ell^2 \rangle = T_L \Lambda_\ell + T_R(1 - \Lambda_\ell)$ on `MagneticChain.uniform 2 1 1 1 1 1 .fixed` at $T_L = T_R = 1$ (where the left-hand side equals $2$ and the right-hand side equals $1$).

### 4. Matrix Block Index `Q_{ℓ+1}` vs. `Q_{ℓ-1}` (`ordered_JStatPV7.tex:467`, Section 3)

- **Compiled source statement**: Line 467 writes $-k P_{\ell-1} - \mathrm{i}\gamma\omega Q_{\ell+1}$ in the `(2, 1)` block of $\Pi_\ell \Omega_R$.
- **Discrepancy**: By Eqs. (27) and (24), the bottom-right block of $\Pi_\ell$ is $-Q_{\ell-1}$, so the `(2, 1)` block of $\Pi_\ell \Omega_R$ is $-k P_{\ell-1} - \mathrm{i}\gamma\omega Q_{\ell-1}$ (which agrees with the linear equations written immediately below on lines 472--473).
- **Counterexample & repair**: `greenBlock_temp_profile_fromCols` in [`TransferMatrix.lean`](Papers/arxiv_2106_12069/TransferMatrix.lean) establishes the exact block relation with $Q_{\ell-1}$, and `tempProfileMatrix_asWritten_counterexample` refutes the printed $Q_{\ell+1}$ block on `MagneticChain.uniform 3 1 1 1 1 1 .fixed` at $\omega = 1, \ell = 1$.

### 5. Swapped Small-`ω` Exponent Labels (`ordered_JStatPV7.tex:509`, Section 4)

- **Compiled source statement**: The summary sentence on line 509 states that $\mathcal{T}_\infty(\omega) \sim \omega^{3/2}$ for free boundary conditions and $\mathcal{T}_\infty(\omega) \sim \omega^{1/2}$ for open boundary conditions.
- **Discrepancy**: As proved later in Section 4 (lines 583 and 648) and stated in the Abstract, Introduction (line 167), and Conclusion (line 656), $\mathcal{T}_\infty(\omega) \sim \omega^{3/2}$ holds for fixed boundary conditions and $\mathcal{T}_\infty(\omega) \sim \omega^{1/2}$ holds for free (open) boundary conditions.
- **Counterexample & repair**: `tendsto_thermoTransmission_fixed_B_ne_zero` and `tendsto_thermoTransmission_free_B_ne_zero` in [`DispersionBands.lean`](Papers/arxiv_2106_12069/DispersionBands.lean) prove the $\omega^{3/2}$ (fixed) and $\omega^{1/2}$ (free) low-frequency scalings, while `tendsto_thermoTransmission_free_div_rpow_three_halves_atTop` proves that $\omega^{-3/2} \mathcal{T}_\infty^{\mathrm{free}}(\omega) \to +\infty$ as $\omega \to 0^+$ whenever $m, k, \gamma > 0$ and $e B \neq 0$.

### 6. Boundary-Condition Wording Slip Inside Fixed-BC Subsection (`ordered_JStatPV7.tex:513`, Section 4)

- **Compiled source statement**: Under "Fixed boundary conditions", after fixing $c_\ell = 2$, line 513 writes *"The expressions for $f_\ell^\pm$ for free boundary conditions can be found exactly from Eq. (26)"* immediately before displaying Eq. (39).
- **Discrepancy**: Equation (39) holds for fixed boundary conditions ($c_\ell = 2$), whereas the free-boundary recurrences ($c_1 = c_N = 1$) satisfy the distinct expressions given on lines 627--628.
- **Witness & repair**: `uniform_fixed_recurF_eq_chebyshevU` and `uniform_free_recurF_eq_chebyshevU` in [`ChebyshevRecurrence.lean`](Papers/arxiv_2106_12069/ChebyshevRecurrence.lean) formalize both boundary conditions, and `uniform_fixed_ne_free_recurF_counterexample` in [`ThermodynamicCurrent.lean`](Papers/arxiv_2106_12069/ThermodynamicCurrent.lean) verifies $(f_2^+)_{\mathrm{fixed}} = 3 \neq 0 = (f_2^+)_{\mathrm{free}}$ on `MagneticChain.uniform 2 1 1 1 1 1` at $\omega = 1$.

### 7. Phase-Amplitude Formulas on Line 555 (`ordered_JStatPV7.tex:555`, Section 4)

- **Compiled source statement**: Line 555 writes
  $$R^\pm(q)\cos(\varphi^\pm(q)) = \frac{2\mathrm{Re}(\alpha^\pm(q)\overline{\beta^\pm(q)})}{\lvert\alpha^\pm(q)\rvert^2 + \lvert\beta^\pm(q)\rvert^2}, \qquad R^\pm(q)\cos(\varphi^\pm(q)) = \frac{\lvert\alpha^\pm(q)\rvert^2 - \lvert\beta^\pm(q)\rvert^2}{\lvert\alpha^\pm(q)\rvert^2 + \lvert\beta^\pm(q)\rvert^2}.$$
- **Discrepancy**: Matching $\lvert\alpha\sin\theta + \beta\cos\theta\rvert^2 = \frac{\lvert\alpha\rvert^2 + \lvert\beta\rvert^2}{2}\bigl(1 + R\sin(2\theta + \varphi)\bigr)$ with $\sin(2\theta + \varphi) = \sin(2\theta)\cos\varphi + \cos(2\theta)\sin\varphi$ requires $R^\pm(q)\sin(\varphi^\pm(q))$ on the left-hand side of the second relation and $\lvert\beta^\pm(q)\rvert^2 - \lvert\alpha^\pm(q)\rvert^2$ (with opposite sign) in its numerator.
- **Counterexample & repair**: `norm_sq_trig_combo_phase_form` in [`ThermodynamicCurrent.lean`](Papers/arxiv_2106_12069/ThermodynamicCurrent.lean) proves the exact trigonometric identity with $\cos\varphi$, $\sin\varphi$, and $\lvert\beta\rvert^2 - \lvert\alpha\rvert^2$, and `phaseParam_asWritten_counterexample` refutes both the duplicate $\cos$ equality and the printed $\lvert\alpha\rvert^2 - \lvert\beta\rvert^2$ relation at $m = k = e = \gamma = 1, B = 2, q = \pi/2$ on the lower dispersion branch.

### 8. Upper-Band Left Endpoint `B / (2m)` vs. `B / m` (`ordered_JStatPV7.tex:583`, Section 4)

- **Compiled source statement**: For $e = k = 1$ and $B > 0$, line 583 writes $[\omega^+(0), \omega^+(\pi)] = [B/(2m), (B + \sqrt{B^2 + 16m})/(2m)]$.
- **Discrepancy**: Evaluating $2m\omega^+(q) = e B + \sqrt{(e B)^2 + 8 m k (1 - \cos q)}$ (`ordered_JStatPV7.tex:498`) at $q = 0$ gives $2m\omega^+(0) = B + B = 2B$, hence $\omega^+(0) = B/m$ rather than $B/(2m)$ (matching Fig. 2, `spec1.png`/`spec2.png`, where $\omega^+(0) = 1$ at $B = 1$ and $\omega^+(0) = 2$ at $B = 2$, as well as Fig. 3, `tau-fxd.png`/`tau-fr.png`).
- **Counterexample & repair**: `bandFreq_zero_of_nonneg` in [`DispersionBands.lean`](Papers/arxiv_2106_12069/DispersionBands.lean) proves $\omega^+(0) = e B / m$ for $e B \ge 0$, and `bandFreq_upper_zero_ne_half` witnesses $\omega^+(0) = 2 \neq 1 = 2/(2\cdot 1)$ at $m = k = e = 1, B = 2$.
