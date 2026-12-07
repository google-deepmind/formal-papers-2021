# Nonhomogeneous Dispersive Water Waves and Painlevé Equations (`arXiv:2106.07388v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Source**: Maciej Błaszak, *Nonhomogeneous Dispersive Water Waves and Painlev\'{e} equations*, `arXiv:2106.07388v2` (`main.tex`, a single-section Letter with compiled equations `(1)`–`(10)`).

### Domain, Topological, and Non-Degeneracy Hypotheses

- **Preconnected domain (`IsPreconnected X`)**: All three stationary-flow equivalence theorems (`isStationaryDeformedDWW1On_iff_exists_painleveII`, `isStationaryDeformedDWW2On_iff_exists_painleveIV`, and `isStationaryDeformedDWW3On_iff_exists_painleveIII`, together with their `*_iff_firstIntegrals` and `*_iff_reducedODE` lemmas) assume `IsPreconnected X` on the open spatial domain `X ⊆ ℝ` so that vanishing spatial derivatives yield global constants of integration on `X` via the mean value theorem.
- **Time-independence convention (`t = 0` vs. `∂_t = 0`)**: The Letter's shorthand "stationary flows, i.e. $t = 0$" (`main.tex` line 446) is formalized as time-independence (`∂_t = 0`), proven equivalent to the stationary equations on any nonempty open time interval `T` (`isDeformedDWW1On_constTime_iff`, `isDeformedDWW2On_constTime_iff`, `isDeformedDWW3On_constTime_iff`).
- **General `c`-shift in $P_{\mathrm{II}}$**: For Eq. `(6)` (source label `2.12a`), `isStationaryDeformedDWW1On_iff_exists_painleveII` absorbs the arbitrary first-integral constant $c \in \mathbb{R}$ into the affine coordinate $\tau = 2x + c$ via $v(x) = 2q(2x + c)$, generalizing the Letter's specialization $c = 0$ ($x = \frac{1}{2}\tau$).
- **Non-degeneracy and degenerate branch in $P_{\mathrm{IV}}$**: For Eq. `(7)` (source label `2.12b`), multiplying the first stationary equation by $\gamma(x) = v(x) + 2x$ requires `∀ x ∈ X, v x + 2 * x ≠ 0` ($\gamma \neq 0$) for the equivalence with $P_{\mathrm{IV}}$ (`isStationaryDeformedDWW2On_iff_exists_painleveIV`). The omitted degenerate branch $\gamma \equiv 0$ ($v(x) = -2x$, $u(x) = -x^2 + c$) is characterized separately in `isStationaryDeformedDWW2On_degenerate_branch`.
- **Real domain and non-degeneracy in $P_{\mathrm{III}}$**: For Eq. `(8)` (source label `2.12c`), the real change of variables $y = x + 1 = \frac{1}{2}\tau^2$ and $z = y v = \tau q$ ($\tau = \sqrt{2(x + 1)} > 0$) requires `∀ x ∈ X, -1 < x` and `∀ x ∈ X, v x ≠ 0` ($z \neq 0$) so that $\tau > 0$ and the $2 \times 2$ integrating system is nonsingular (`isStationaryDeformedDWW3On_iff_exists_painleveIII`).
- **Higher hierarchy notation**: All explicit tri-Hamiltonian hierarchy operators ($n = 1, 2$), master symmetries ($m = -1, 0, 1$), and Virasoro Lie brackets are formalized; unquantified formal symbolic expressions for $\mathcal{K}_n$ ($n \ge 3$) and $\sigma_m$ ($m \ge 2$) involving nonlocal $\partial_x^{-1}$ without a global function-space domain are omitted.

### Intermediate Algebraic Slips in `arXiv:2106.07388v2`

All three main Painlevé equivalences announced in the Letter (stationary Eq. `(6)` [source label `2.12a`] $\leftrightarrow P_{\mathrm{II}}$ Eq. `(1)` [source label `1.1`], stationary Eq. `(7)` [source label `2.12b`] $\leftrightarrow P_{\mathrm{IV}}$ Eq. `(3)` [source label `1.3`], and stationary Eq. `(8)` [source label `2.12c`] $\leftrightarrow P_{\mathrm{III}}(0, \beta, 4, \delta)$ Eq. `(2)` [source label `1.2`]) hold, with the following intermediate algebraic slips in `arXiv:2106.07388v2`:

1. **Unnumbered equation on `main.tex` line 474 (first integral of stationary Eq. `(6)` [source label `2.12a`])**:
   - **Compiled statement**: Integrating
     $$0 = -\left(\frac{1}{2} v \partial_x + \frac{1}{2}\partial_x v\right)\left(u + \frac{3}{4} v^2 + 2x\right) + \left(\frac{1}{4} v_{xx} + \frac{3}{2} u v + \frac{5}{8} v^3 + x v\right)_x$$
     after substituting $u + \frac{3}{4} v^2 + 2x = -c$ (line 473), line 474 prints
     $$0 = \frac{1}{2} c_1 v_x + \frac{1}{4} v_{xx} + \frac{3}{2} u v + \frac{5}{8} v^3 + x v - 2\alpha.$$
   - **Mathematical issue**: Substituting $u + \frac{3}{4} v^2 + 2x = -c$ gives $-\frac{1}{2}\partial_x(v(-c)) = \frac{1}{2} c v_x$, whose antiderivative with respect to $x$ is $\frac{1}{2} c v$, not $\frac{1}{2} c_1 v_x$. Indeed, eliminating $u$ from $\frac{1}{2} c v$ produces the author's next equation $\frac{1}{4} v_{xx} = \frac{1}{2} v^3 + c v + 2x v + 2\alpha$ on line 479, whereas $\frac{1}{2} c_1 v_x$ fails on the rational stationary solution $v(x) = -2/(2x + 1)$, $u(x) = -3/(2x + 1)^2 - 2x - 1$ on $(-1/2, \infty)$.
   - **Counterexample and formalization**: Counterexample formalized in `Papers.arxiv_2106_07388.counterexample_line330_vx_typo` (`Papers/arxiv_2106_07388/Errata.lean`); adjusted formulation formalized in `Papers.arxiv_2106_07388.stationaryDWW1_totalDeriv_identity` and `Papers.arxiv_2106_07388.isStationaryDeformedDWW1On_iff_firstIntegrals` (`Papers/arxiv_2106_07388/PainleveIIEquiv.lean`).

2. **Unnumbered equations on `main.tex` lines 517, 523, 528–529, and 533 (integrating factor and rescaling for stationary Eq. `(7)` [source label `2.12b`])**:
   - **Compiled statement**: Line 517 states
     $$\gamma \left(\frac{1}{4}\partial_x^3 + \frac{1}{2} u \partial_x + \frac{1}{2}\partial_x u\right) \gamma = \left(\gamma \gamma_{xx} - \frac{1}{2}\gamma_x^2 + u \gamma^2\right)_x$$
     and line 533 rescales the resulting reduced ODE by $\gamma = -2^{1/4} q$, $x = 2^{1/4}\tau$, $2^{-1/2} c = \alpha$ to reach $P_{\mathrm{IV}}$ Eq. `(3)` [source label `1.3`].
   - **Mathematical issue**: Expanding the product rule gives $\gamma(\frac{1}{2} u \gamma_x + \frac{1}{2}(u\gamma)_x) = \frac{1}{2}(u\gamma^2)_x = \frac{1}{4}(2 u \gamma^2)_x$, so
     $$\gamma \left(\frac{1}{4}\partial_x^3 + \frac{1}{2} u \partial_x + \frac{1}{2}\partial_x u\right) \gamma = \frac{1}{4}\left(\gamma \gamma_{xx} - \frac{1}{2}\gamma_x^2 + 2 u \gamma^2\right)_x.$$
     Because line 517 omitted the factor $\frac{1}{4}$ on the derivative terms without doubling $u\gamma^2$ (propagating into line 523), lines 528–529 halved the $\gamma^4, x\gamma^3, (x^2 - c)\gamma^2$ coefficients, and line 533 introduced the $2^{1/4}$ scaling to restore them. Using the literal $2^{1/4}$ map from line 533 on the rational $P_{\mathrm{IV}}(1, -8)$ solution $q(\tau) = -2\tau - \tau^{-1}$ produces $v(x) = \sqrt{2}\,x^{-1}$ and $u(x) = -\frac{3}{2} x^{-2}$, which does not satisfy stationary Eq. `(7)`. With the exact $2 u \gamma^2$ coefficient, the reduced ODE transforms directly into $P_{\mathrm{IV}}$ Eq. `(3)` under $\gamma = -q$, $x = \tau$, $c = \alpha$.
   - **Counterexample and formalization**: Counterexamples formalized in `Papers.arxiv_2106_07388.counterexample_line372_integratingFactor` and `Papers.arxiv_2106_07388.counterexample_line388_quarterPower_rescaling` (`Papers/arxiv_2106_07388/Errata.lean`); adjusted formulation formalized in `Papers.arxiv_2106_07388.stationaryDWW2_integratingFactor_identity`, `Papers.arxiv_2106_07388.isStationaryDeformedDWW2On_iff_reducedODE`, and `Papers.arxiv_2106_07388.isStationaryDeformedDWW2On_iff_exists_painleveIV` (`Papers/arxiv_2106_07388/PainleveIVEquiv.lean`).

3. **Unnumbered equation on `main.tex` line 600 (elimination of $u$ for stationary Eq. `(8)` [source label `2.12c`])**:
   - **Compiled statement**: Eliminating $u$ between $0 = z z_{yy} - \frac{1}{2} z_y^2 + 2 u z^2 + \delta$ (line 593) and $0 = \frac{1}{2} y z_{yy} - \frac{1}{2} z_y + 2 y u z + \frac{1}{2} v z^2 + \frac{1}{2}\beta$ (line 595) by forming $y \cdot (593) - z \cdot (595) = 0$, line 600 prints
     $$y z z_{yy} = y z_y^2 - z z_y + \frac{1}{y} z^4 + \frac{1}{2}\beta z + \alpha y.$$
   - **Mathematical issue**: Forming $2\big(y \cdot (593) - z \cdot (595)\big) = 0$ yields
     $$y z z_{yy} = y z_y^2 - z z_y + \frac{1}{y} z^4 + \beta z - 2\delta y$$
     (with $+\beta z$ rather than $+\frac{1}{2}\beta z$, and $-2\delta y$ rather than the unbound $+\alpha y$). Under $z = \tau q$, $y = \frac{1}{2}\tau^2$ (line 605), this becomes $\tau q q_{\tau\tau} = \tau q_\tau^2 - q q_\tau + 4\tau q^4 + (2\beta)q + (-2\delta)\tau$, which is Eq. `(10)` [source label `3.5`] after renaming the free integration constants $(\beta', \delta') = (2\beta, -2\delta)$.
   - **Counterexample and formalization**: Counterexample formalized in `Papers.arxiv_2106_07388.counterexample_line451_halfBeta_typo` (`Papers/arxiv_2106_07388/Errata.lean`); adjusted formulation formalized in `Papers.arxiv_2106_07388.isStationaryDeformedDWW3On_iff_reducedODE`, `Papers.arxiv_2106_07388.reducedODE_dww3_iff_isPainleveIIIOn`, and `Papers.arxiv_2106_07388.isStationaryDeformedDWW3On_iff_exists_painleveIII` (`Papers/arxiv_2106_07388/PainleveIIIEquiv.lean`).

## Source & Attribution

- **Title**: *Nonhomogeneous Dispersive Water Waves and Painlev\'{e} equations*
- **Author(s)**: Maciej Błaszak
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2106.07388 (`arXiv:2106.07388v2`); DOI: https://doi.org/10.46298/ocnmp.7602; Open Communications in Nonlinear Mathematical Physics, Volume 1 (July 23, 2021) ocnmp:7602
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

This directory formalizes the mathematical content of `arXiv:2106.07388v2` inside `namespace Papers.arxiv_2106_07388` across the submodules `Papers.arxiv_2106_07388.Hierarchy`, `Papers.arxiv_2106_07388.Virasoro`, `Papers.arxiv_2106_07388.Deformations`, `Papers.arxiv_2106_07388.PainleveIIEquiv`, `Papers.arxiv_2106_07388.PainleveIVEquiv`, `Papers.arxiv_2106_07388.PainleveIIIEquiv`, and `Papers.arxiv_2106_07388.Errata`, built on canonical classical ODE carriers (`ODE.IsPainleveIIOn`, `ODE.IsPainleveII`, `ODE.IsPainleveIIIOn`, `ODE.IsPainleveIII`, `ODE.IsPainleveIVOn`, `ODE.IsPainleveIV`) in `PaperLib/Analysis/ODE/PainleveEquations.lean`.

Every declaration in `PaperLib/Analysis/ODE/PainleveEquations.lean` and `Papers/arxiv_2106_07388/` depends only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero unproved conjecture hypotheses.

## Module Map

| Module | Source Coverage (`arXiv:2106.07388v2`) | Key Declarations |
| --- | --- | --- |
| `PaperLib/Analysis/ODE/PainleveEquations.lean` | Eqs. `(1)`–`(3)` [source labels `1.1`–`1.3`] (`main.tex` lines 221–233) | `ODE.IsPainleveIIOn`, `ODE.IsPainleveII`, `ODE.IsPainleveIIIOn`, `ODE.IsPainleveIII`, `ODE.IsPainleveIVOn`, `ODE.IsPainleveIV`, smoothness bootstrap theorems, and rational / power-law / polynomial witnesses |
| `Papers/arxiv_2106_07388/Hierarchy.lean` | Eqs. `(4)`–`(5)` [source labels `2.0`, `2.2`] (`main.tex` lines 237–415) | `IsDWWSolutionOn`, `IsDWWSpectralEigenfunctionOn`, `pi0`, `pi1`, `pi2`, `recursionOp`, `recursionAdjoint`, `hamiltonianDensity0/1/2`, `gamma0/1/2`, `flowK1/2`, `seedZeta`, `sigmaNegOne/Zero/One`, tri-Hamiltonian and recursion identities |
| `Papers/arxiv_2106_07388/Virasoro.lean` | Virasoro algebra and variational derivatives (`main.tex` lines 295–415) | `fieldDirectionalDeriv`, `fieldLieBracket`, `variationalDeriv_hamiltonianDensity0/1/2`, and all Lie bracket identities $[\mathcal{K}_1, \mathcal{K}_2] = 0$, $[\sigma_m, \mathcal{K}_n] = n \mathcal{K}_{n+m}$, $[\sigma_m, \sigma_n] = (n - m)\sigma_{n+m}$ |
| `Papers/arxiv_2106_07388/Deformations.lean` | Eqs. `(6)`–`(9)` [source labels `2.12a`–`2.12c`, `3.4`] (`main.tex` lines 429–460, 539–551) | `IsDeformedDWW1On`, `IsDeformedDWW2On`, `IsDeformedDWW3On`, `isDeformedDWW{1,2,3}On_iff_pi{0,1,2}`, `IsStationaryDeformedDWW{1,2,3}On`, `isDeformedDWW{1,2,3}On_constTime_iff`, `isStationaryDeformedDWW{1,2,3}On_iff_pi{0,1,2}` |
| `Papers/arxiv_2106_07388/PainleveIIEquiv.lean` | Stationary Eq. `(6)` [source label `2.12a`] $\leftrightarrow$ $P_{\mathrm{II}}$ Eq. `(1)` (`main.tex` lines 461–493) | `stationaryDWW1_totalDeriv_identity`, `isStationaryDeformedDWW1On_iff_firstIntegrals`, `isStationaryDeformedDWW1On_iff_reducedODE`, `reducedODE_dww1_iff_isPainleveIIOn`, `isStationaryDeformedDWW1On_iff_exists_painleveII`, `stationaryDWW1_of_isPainleveIIOn`, `stationaryDWW1_of_isPainleveII`, `isStationaryDeformedDWW1On_rational_witness` |
| `Papers/arxiv_2106_07388/PainleveIVEquiv.lean` | Stationary Eq. `(7)` [source label `2.12b`] $\leftrightarrow$ $P_{\mathrm{IV}}$ Eq. `(3)` (`main.tex` lines 494–538) | `stationaryDWW2_integratingFactor_identity`, `isStationaryDeformedDWW2On_degenerate_branch`, `isStationaryDeformedDWW2On_iff_firstIntegrals`, `isStationaryDeformedDWW2On_iff_reducedODE`, `reducedODE_dww2_iff_isPainleveIVOn`, `isStationaryDeformedDWW2On_iff_exists_painleveIV`, `stationaryDWW2_of_isPainleveIVOn`, `isStationaryDeformedDWW2On_linear_witness`, `isStationaryDeformedDWW2On_rational_witness` |
| `Papers/arxiv_2106_07388/PainleveIIIEquiv.lean` | Stationary Eq. `(8)` [source label `2.12c`] & Eqs. `(9)`–`(10)` [source labels `3.4`–`3.5`] $\leftrightarrow$ $P_{\mathrm{III}}$ Eq. `(2)` (`main.tex` lines 539–612) | `pi2_matrix_integratingFactor`, `isStationaryDeformedDWW3On_iff_firstIntegrals`, `isStationaryDeformedDWW3On_iff_reducedODE`, `reducedODE_dww3_iff_isPainleveIIIOn`, `isStationaryDeformedDWW3On_iff_exists_painleveIII`, `stationaryDWW3_of_isPainleveIIIOn`, `isStationaryDeformedDWW3On_const_painleve_witness`, `isStationaryDeformedDWW3On_rpow_witness` |
| `Papers/arxiv_2106_07388/Errata.lean` | Intermediate algebraic slips in `main.tex` lines 474, 517, 533, 600 | `counterexample_line330_vx_typo`, `counterexample_line372_integratingFactor`, `counterexample_line388_quarterPower_rescaling`, `counterexample_line451_halfBeta_typo` |

See `## Formalization Notes` for details on the domain hypotheses and intermediate algebraic slips in `arXiv:2106.07388v2`.
