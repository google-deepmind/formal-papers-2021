# Formalization of `arXiv:2107.09342v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joydeep Majhi and Subir Ghosh, *Uncertainty Relations for the Relativistic
Jackiw-Nair Anyon: A First Principles Derivation* (`v1` manuscript title: *Anyons Live in
Non-Commutative Space: A First Principles Demonstration*,
[`arXiv:2107.09342v2`](https://arxiv.org/abs/2107.09342), DOI
[`10.1209/0295-5075/ad0670`](https://doi.org/10.1209/0295-5075/ad0670)).

**Scope and Refutation Notice:** All sound mathematical definitions, anyon probability current
conservation (`EPL_clean.tex:146-153`), Lorentz-generator self-adjointness
(`EPL_clean.tex:156-225`), Berry-geometry identities, heuristic anyon equation-of-state virial
expansion (`EPL_clean.tex:370-388`), electron commutative-space results (`EPL_clean.tex:391-437`),
and anyon Heisenberg uncertainty relation (HUR) derivations (`EPL_clean.tex:286-367`) in
`arXiv:2107.09342v2` (`EPL_clean.tex`) are formalized under standard Lean axioms. For the
noncommutative-space variational section (`EPL_clean.tex:227-284`, Eqs. (24)–(28), Figs. 1–2), the
paper's key claim that the $d = 0$ radial equation admits a positive lowest eigenvalue
$\Theta_{xy(0)} \approx 0.002$ is **mathematically false** because an omitted
$-\frac{1}{2(1+d^2 q^2)q^2}$ potential term makes both the $d = 0$ and finite-$d$ printed radial
Rayleigh quotients unbounded below (`¬ BddBelow`). In addition, the prose claims asserting that
angular contributions can only increase $\bar{\Theta}_{xy}$ (`EPL_clean.tex:246`) and
$\bar{\Theta}_{xp}$ (`EPL_clean.tex:302`) are both refuted by explicit smooth compactly supported
$k = -1$ angular modes lowering $\Delta x^2 \Delta y^2$ and $\gamma(v) := \sqrt{\Delta r^2(v)\,\Delta p^2(v)}$ (`anyonHURProduct`, denoted $\bar{\Theta}_{xp}$ in `EPL_clean.tex:302`) strictly below the radial
mode at identical norm and momentum dispersion. We prove public standard-Lean-axiom refutations of
these claims together with the **repaired** uncertainty theorems (a uniform positive radial bound
$\Delta x^2 = \Delta y^2 \ge \frac{\lambda}{4 m^2} > 0$ for $\lambda > 0$, a state-dependent
Berry-curvature bound for all smooth envelopes, and global unrestricted $\inf_{v \neq 0} \Delta x^2
\Delta y^2 = 0$), omitting only broken downstream claims asserting a positive minimum for the
un-repaired operator. See `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Uncertainty Relations for the Relativistic Jackiw-Nair Anyon: A First Principles Derivation*
- **Author(s)**: Joydeep Majhi, Subir Ghosh
- **Copyright**: Copyright © 2021 Joydeep Majhi, Subir Ghosh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.09342 (`arXiv:2107.09342v2`); DOI: https://doi.org/10.1209/0295-5075/ad0670; arXiv hep-th (2021; v2 Oct 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Formalization Notes

1. **Unboundedness below of the printed noncommutative radial operator (Eqs. (26)–(28), Figs. 1–2, `EPL_clean.tex:227-284`, `arXiv:2107.09342v2`)**:
   In `EPL_clean.tex:229-243`, the spinor derivative expansion for $\Delta x^2$ and $\Delta y^2$
   omits the diagonal mass contribution $\frac{m^2}{2 E^2}$ in the
   $(p^2 - p_x^2)/p^4 = \sin^2\theta/p^2$ (and $\cos^2\theta/p^2$) coefficient. Consequently, the
   printed radial potential $U^{(x,y)}_{(d,\lambda)}(q)$ (`paperNcPotential`) differs from the exact
   covariant radial potential (`trueNcPotential`) by $-\frac{1}{2(1 + d^2 q^2) q^2}$ for $q \neq 0$.
   At $d = 0$, the printed operator $-\partial_q^2 - \frac{1}{q}\partial_q - \frac{1}{2 q^2}$ in
   $L^2((0,\infty), q\,dq)$ has coupling $-1/2 < 0$ (below the 2D Hardy threshold $0$), so
   logarithmic scaling $v_{K,\varepsilon}(q) = \psi(\log(q/\varepsilon)/K)$ drives the Rayleigh
   quotient to $-\infty$ (`Papers.arxiv_2107_09342.not_exists_pos_lower_bound_paperNcRayleighD0`,
   `Papers.arxiv_2107_09342.not_bddBelow_paperNcRayleighD0`,
   [`Papers/arxiv_2107_09342/AnyonNoncommutative.lean`](Papers/arxiv_2107_09342/AnyonNoncommutative.lean)),
   negating the printed Eq. (28) (`EPL_clean.tex:264-271`, Fig. 2) claim that the $d \to 0$ radial
   equation admits a positive lowest eigenvalue $\Theta_{xy(0)} \approx 0.002$ yielding
   $\Delta x^2 \Delta y^2 = \hbar^2 \bar{\Theta}_{xy}^2 > 0$. Likewise, omitting
   $-\frac{1}{2(1+d^2 q^2)q^2}$ leaves `paperNcRayleigh d lam` unbounded below (`¬ BddBelow`) for
   every $d \ge 0$ and $\lambda \in \mathbb{R}$, negating the finite-$d$ radial variational Eq. (26)
   (`EPL_clean.tex:249-259`, with potential Eq. (27))
   (`Papers.arxiv_2107_09342.not_bddBelow_paperNcRayleigh`,
   `Papers.arxiv_2107_09342.exists_smooth_radial_paperNcRayleigh_lt`,
   `Papers.arxiv_2107_09342.paperNcRayleighD0_eq_operator_expectation`,
   `Papers.arxiv_2107_09342.paperNcRayleigh_eq_operator_expectation`), proved under standard Lean
   axioms (`propext`, `Classical.choice`, `Quot.sound`). Standing-hypothesis non-vacuity is
   verified by `Papers.arxiv_2107_09342.standing_hypotheses_nonempty`
   ([`Papers/arxiv_2107_09342/AnyonNoncommutativeBounds.lean`](Papers/arxiv_2107_09342/AnyonNoncommutativeBounds.lean)).
   Downstream results depending on Eq. (28) (`EPL_clean.tex:265`) were not formalized: existence of
   a positive ground-state eigenvalue $\Theta_{xy(0)} \approx 0.002$ for Eq. (28)
   (`EPL_clean.tex:264-271`, Fig. 2) and the universal state-independent coordinate uncertainty
   bound $\Delta x^2 \Delta y^2 = \hbar^2 \bar{\Theta}_{xy}^2 > 0$
   (`EPL_clean.tex:31, 38, 248, 271, 439`, together with substituting a universal positive
   $\Theta_{xy(0)}$ into the heuristic virial expansion Eq. (39), `EPL_clean.tex:386`). Using the
   exact covariant dispersion integrals, we prove the repaired bounds: radial states satisfy
   $\Delta x^2 = \Delta y^2 \ge \frac{\lambda}{4 m^2} > 0$ for $\lambda > 0$ (sharpened to
   $\frac{\lambda(1 + 2\lambda)}{4 m^2}$ for $0 \le \lambda \le 1$,
   `Papers.arxiv_2107_09342.anyonDispersionXY_radial_ge`), $\inf = 0$ at $\lambda = 0$
   (`Papers.arxiv_2107_09342.sInf_radial_anyonDispersion_prod_at_zero`), every fixed smooth
   compactly supported envelope satisfies the Berry-curvature bound
   $\Delta x^2(v)\,\Delta y^2(v) \ge \left(\frac{1}{2}\langle F_{xy} \rangle_v\right)^2 > 0$
   (`Papers.arxiv_2107_09342.anyonDispersion_prod_ge_berryCurvature`,
   `Papers.arxiv_2107_09342.anyonDispersion_prod_pos_of_smooth`), while anisotropic shifted bumps
   yield global unrestricted $\inf_{v \neq 0} \Delta x^2(v)\,\Delta y^2(v) = 0$
   (`Papers.arxiv_2107_09342.sInf_anyonDispersion_prod_eq_zero`).

2. **Angular-mode reductions in the anyon spatial and phase-space uncertainty relations (`EPL_clean.tex:246, 302`, `arXiv:2107.09342v2`)**:
   Because the Berry-connection current term is linear in the angular momentum quantum number $k$,
   taking the smooth compactly supported $k = -1$ mode
   $v_1(\mathbf{p}) = \frac{p_x - i p_y}{r}\varphi(r)$ strictly decreases $\Delta x^2 \Delta y^2$
   (`Papers.arxiv_2107_09342.exists_angular_mode_nc_prod_lt`,
   [`Papers/arxiv_2107_09342/AnyonHeisenbergURAngular.lean`](Papers/arxiv_2107_09342/AnyonHeisenbergURAngular.lean),
   negating the unnumbered prose assertion at `EPL_clean.tex:246`, motivating Eq. (26), that
   angular contributions can only increase $\bar{\Theta}_{xy}$), $\Delta r^2$, and $\gamma(v)$
   (`anyonHURProduct`, `Papers.arxiv_2107_09342.angular_mode_covarDispersion_diff`,
   `Papers.arxiv_2107_09342.exists_angular_mode_hur_lt`, negating the unnumbered prose assertion at
   `EPL_clean.tex:302`, motivating Eqs. (32)–(33), that angular contributions can only increase
   $\bar{\Theta}_{xp}$) relative to the radial mode $v_0(\mathbf{p}) = \varphi(r)$ at identical
   norm and momentum dispersion for all $\lambda \ge 0$ and $m > 0$, proved under standard Lean
   axioms. Independently, the unconditional non-radial covariant HUR bound $1 \le \gamma(v)$ holds
   for all nonzero compactly supported $C^1$ envelopes
   (`Papers.arxiv_2107_09342.anyonHURProduct_ge_one_nonradial`).

3. **Sign in the electron radial dispersion integrand (Eq. (40), `EPL_clean.tex:394`, `arXiv:2107.09342v2`)**:
   `EPL_clean.tex:394` prints $+\frac{m}{E}$ inside
   $\left(1 + \frac{m}{E} + \frac{m^2 p^2}{4 E^4}\right)|f(p)|^2$, whereas exact spherical
   integration of the spinor curvature term gives $-\frac{m}{E}$ (matching Eq. (42), `EPL_clean.tex:406`).
   Verified by `Papers.arxiv_2107_09342.electronXAngularIntegral_eq`,
   `Papers.arxiv_2107_09342.electronYAngularIntegral_eq`,
   `Papers.arxiv_2107_09342.electronEq90_diff`, and
   `Papers.arxiv_2107_09342.electronEq90_witness`.

4. **Angular normalization factor $1/3$ in the electron radial equation (Eqs. (40), (42), (43), `EPL_clean.tex:406, 412`, `arXiv:2107.09342v2`)**:
   While `EPL_clean.tex:393` retains the factor $\frac{4\pi}{3 N^2}$ (giving ratio
   $\frac{4\pi/3}{4\pi} = \frac{1}{3}$ relative to $N^2 = 4\pi \int_0^\infty p^2 |f(p)|^2\,dp$,
   verified by `Papers.arxiv_2107_09342.electronAngularNormalizationRatio` and
   `Papers.arxiv_2107_09342.electronMomentumRadialDispersion_rescaling`), passing from
   `EPL_clean.tex:393` to the radial equations `EPL_clean.tex:406, 412` omits this positive $1/3$
   scalar factor; neither $V_d^{(x,y)}(q)$ (`EPL_clean.tex:417`) nor the infimum $\sigma_0 = 0$
   (`Papers.arxiv_2107_09342.sInf_rayleighD0_eq_zero`) is affected.

5. **Factor of $2$ in printed anyon $\Delta r^2$ potential (Eqs. (31)–(34), `EPL_clean.tex:296-318`, `arXiv:2107.09342v2`)**:
   The printed potential in `EPL_clean.tex:298-299, 316-317` equals twice the exact radial covariant
   trace potential (`Papers.arxiv_2107_09342.paperPotentialRP_eq_two_mul_true`,
   `Papers.arxiv_2107_09342.anyonDispersion_radial`). Both the printed ($1 + \sqrt{3}$) and
   repaired ($1 + \sqrt{3/2}$) ultrarelativistic $d \to \infty, \lambda = 0$ limits are formalized
   in [`Papers/arxiv_2107_09342/AnyonHeisenbergURLimits.lean`](Papers/arxiv_2107_09342/AnyonHeisenbergURLimits.lean).

6. **Missing diagonal mass term $\frac{m^2}{2 E^2 p^2}$ in printed anyon $\Delta x^2$ and $\Delta y^2$ (Eqs. (24)–(27), `EPL_clean.tex:229-243, 250-259`, `arXiv:2107.09342v2`)**:
   Verified pointwise and after radial averaging by
   `Papers.arxiv_2107_09342.paperPotentialXY_diff_true`,
   `Papers.arxiv_2107_09342.paperPotentialXY_zero_diff_true`,
   `Papers.arxiv_2107_09342.paperPotentialXYRadial_diff_true`,
   `Papers.arxiv_2107_09342.paperPotentialXY_neg_witness`, and
   `Papers.arxiv_2107_09342.paperPotentialXYRadial_neg_witness`.

7. **Rounding in Table 1 at $d = \infty, \lambda = 0$ (`EPL_clean.tex:350, 360`, `arXiv:2107.09342v2`)**:
   Table 1 rounds the exact analytical value $\gamma_{(\infty,0)} = 1 + \sqrt{3} \in (2.732, 2.7321)$
   to `2.73` (`Papers.arxiv_2107_09342.hurLimitInfty_groundState_eigenvalue`,
   `Papers.arxiv_2107_09342.hurLimitInfty_table1_bounds`).

8. **Section 6 heuristic equation-of-state discussion and typographical notes (Eqs. (21), (37)–(39), `EPL_clean.tex:208, 370-388`, `arXiv:2107.09342v2`)**:
   Section "Anyon equation of state and the NC parameter $\Theta_{xy}$" (`EPL_clean.tex:370-388`)
   explicitly flags its virial substitution $\nu\lambda^2 \mapsto \nu\Theta_{xy}$ as a heuristic
   presentation (`EPL_clean.tex:388`); [`Papers/arxiv_2107_09342/AnyonEquationOfState.lean`](Papers/arxiv_2107_09342/AnyonEquationOfState.lean)
   formalizes the thermal wavelength, virial pressure ratio convergence, and radial uncertainty
   virial bound without assuming a state-independent $\Theta_{xy(0)} > 0$. In `EPL_clean.tex:208`,
   the conjugated left-hand side of $\langle K^0 f^\lambda, f^\lambda \rangle = E\lambda/m$ prints an
   extraneous `k^0` factor; [`Papers/arxiv_2107_09342/AnyonCurrentAndSelfAdjointness.lean`](Papers/arxiv_2107_09342/AnyonCurrentAndSelfAdjointness.lean)
   proves the exact self-adjointness identity (`sum_star_mul_kZeroOp_eq`,
   `anyonWavefunction_kVecOp_selfAdjoint`). (Note: in `arXiv:2107.09342v2`, the authors resolved
   the `v1` Robertson converse error at `EPL_clean.tex:40, 49` and the `v1` $K^0$ index typo at
   `EPL_clean.tex:131, 164, 176`.)

## Module Structure

All declarations live in `namespace Papers.arxiv_2107_09342` and are re-exported by
[`Papers/arxiv_2107_09342.lean`](Papers/arxiv_2107_09342/):

- [`Papers/arxiv_2107_09342/Formalism.lean`](Papers/arxiv_2107_09342/Formalism.lean): Robertson–Heisenberg uncertainty relation (Eq. (1), `EPL_clean.tex:39-41`) via `QuantumInformation.robertson_schrodinger_uncertainty`, non-sufficiency witness confirming `EPL_clean.tex:49` (`exists_commuting_symmetric_positive_uncertainty`), $2\pi$-unitary physics Fourier transform `physFourier` / `physFourierInv` on Schwartz space, Plancherel norm preservation (`EPL_clean.tex:81, 85`), translation invariance of momentum moments (`EPL_clean.tex:83`), and the position-to-momentum-gradient identity (`EPL_clean.tex:95`).
- [`Papers/arxiv_2107_09342/ElectronCommutative.lean`](Papers/arxiv_2107_09342/ElectronCommutative.lean): 3+1D electron spherical angular integrand terms (`EPL_clean.tex:391-395`), exact 2D angular integration over $(\theta,\phi)$ (documenting the `EPL_clean.tex:394` $+m/E$ sign discrepancy and the `1/3` ratio relative to `4π` omitted in `EPL_clean.tex:406, 412`), and rescaled potential $V_d^{(x,y)}(q)$ (`EPL_clean.tex:417`, Fig. 5) positivity, bounds, $d \to 0$, $d \to \infty$, and $q \to \infty$ limits (`EPL_clean.tex:426-436`).
- [`Papers/arxiv_2107_09342/ElectronCommutativeVariational.lean`](Papers/arxiv_2107_09342/ElectronCommutativeVariational.lean): 3D radial differential operators $-\partial_q^2 - \frac{2}{q}\partial_q + V_d(q)$ (Eq. (43), `EPL_clean.tex:412`; Eqs. (45)–(46), `EPL_clean.tex:430-434`), $L^2((0,\infty), q^2 dq)$ integration-by-parts, operator-expectation, and Dirichlet-interval eigenfunction Rayleigh identities (`rayleigh*_eq_operator_expectation`, `rayleigh*_eq_of_eigen_on_Icc`), exact $p = m d q$ radial dispersion rescaling bridge (`electronMomentumRadialDispersion_rescaling`), variational separation $\sigma_0 < \sigma_\infty$, and proof that $\inf \sigma_0 = 0$ (`sInf_rayleighD0_eq_zero`).
- [`Papers/arxiv_2107_09342/AnyonWavefunction.lean`](Papers/arxiv_2107_09342/AnyonWavefunction.lean): 2+1D spin-1 polarization vector $F^a(p)$ (Eq. (10), `EPL_clean.tex:111-121`, transversality, spin-1 equation Eq. (9), `EPL_clean.tex:101-104`, unit norm), Pochhammer/Gamma negative-binomial series and moment identities, infinite-component Jackiw–Nair anyon wavefunction $f_n^{a+}(p)$ (Eq. (13), `EPL_clean.tex:137-141`) in $\ell^2(\mathbb{N}; \mathbb{C}^3)$, `so(2,1)` ladder operators $K^0, K^+, K^-$ (Eqs. (12), (16)–(17), `EPL_clean.tex:131-133, 164-181`), and proof of the Jackiw–Nair dynamical equation and subsidiary constraint (Eq. (11), `EPL_clean.tex:124`).
- [`Papers/arxiv_2107_09342/AnyonCurrentAndSelfAdjointness.lean`](Papers/arxiv_2107_09342/AnyonCurrentAndSelfAdjointness.lean): Explicit matrix elements of the discrete-series `so(2,1)` Lorentz generators $K^a$ (`EPL_clean.tex:164-181`), finite-support Hermiticity, six exact infinite-series expectation identities establishing $\langle f, K^a f \rangle = \langle K^a f, f \rangle = P^a \lambda / m$ (`EPL_clean.tex:156-225`), and the Jackiw–Nair probability three-current $j^a$ (Eq. (14), `EPL_clean.tex:146-153`) with single-mode evaluation, two-mode divergence cancellation, and spacetime current conservation (`anyonWavepacket_current_conservation`).
- [`Papers/arxiv_2107_09342/AnyonGeometry.lean`](Papers/arxiv_2107_09342/AnyonGeometry.lean): Momentum-space Berry connection $A_x, A_y$, Berry curvature $F_{xy}$, Fubini–Study quantum metric $g_{xx}, g_{yy}$, exact and printed dispersion potentials, and componentwise momentum derivatives of $f_n^{a+}(p)$ (`EPL_clean.tex:229-260, 296-318`).
- [`Papers/arxiv_2107_09342/AnyonBerryMetric.lean`](Papers/arxiv_2107_09342/AnyonBerryMetric.lean): Infinite-series summation of mode derivatives yielding the Berry connection, Berry curvature curl identity, quantum metric determinant identity, positivity bounds, and covariant-derivative dispersion decompositions (`EPL_clean.tex:229-243, 296-307`).
- [`Papers/arxiv_2107_09342/AnyonDispersions.lean`](Papers/arxiv_2107_09342/AnyonDispersions.lean): Polar coordinate reductions for $\Delta r^2$, $\Delta x^2$, and $\Delta y^2$ (`EPL_clean.tex:229-260, 296-318`), sharp upper/lower bounds and $q \to \infty$ asymptotics for `truePotentialRP`, and explicit comparisons for the factor of $2$ in the printed $\Delta r^2$ potential (`EPL_clean.tex:298-299, 316-317`) and missing $\frac{m^2}{2 E^2 p^2}$ term in printed $\Delta x^2$/$\Delta y^2$ (`EPL_clean.tex:231-232, 241-242`).
- [`Papers/arxiv_2107_09342/AnyonHeisenbergUR.lean`](Papers/arxiv_2107_09342/AnyonHeisenbergUR.lean): Momentum-space dispersion and HUR product, Schwartz-space Plancherel bridge for anyon spinors (`exists_schwartz_anyonSpinor_zero`), unconditional covariant non-radial HUR lower bound (`anyonHURProduct_ge_one_nonradial`), radial variational rescaling (`EPL_clean.tex:305-317`), Rayleigh quotient `hurRayleigh`, and AM–GM Rayleigh equality characterization.
- [`Papers/arxiv_2107_09342/AnyonHeisenbergURLimits.lean`](Papers/arxiv_2107_09342/AnyonHeisenbergURLimits.lean): 2D Darboux factorization ground-state theorem for $q^2 + \alpha^2/q^2$ on finite-energy Sobolev states (`IsAdmissibleHurState`), $d \to 0$ non-relativistic limit $\gamma_0 = 1$ with Gaussian $v_0(q) = e^{-q^2/2}$ (`EPL_clean.tex:333-340`), $d \to \infty, \lambda = 0$ ultrarelativistic limits for both printed ($\gamma_{(\infty,0)} = 1 + \sqrt{3}$, `EPL_clean.tex:345-350`) and repaired ($\gamma = 1 + \sqrt{3/2}$) potentials, $\lambda > 0$ large-$d$ divergence, and Table 1 eigenvalue bounds (`EPL_clean.tex:352-365`).
- [`Papers/arxiv_2107_09342/AnyonHeisenbergURAngular.lean`](Papers/arxiv_2107_09342/AnyonHeisenbergURAngular.lean): Explicit smooth compactly supported $k = -1$ angular-mode counterexamples (`exists_angular_mode_nc_prod_lt`, `exists_angular_mode_hur_lt`) refuting the radial-minimization claims at `EPL_clean.tex:246` and `EPL_clean.tex:302`.
- [`Papers/arxiv_2107_09342/AnyonNoncommutative.lean`](Papers/arxiv_2107_09342/AnyonNoncommutative.lean): Rescaled printed and repaired noncommutative potentials $U_{(d,\lambda)}^{(x,y)}(q)$, exact potential difference $-\frac{1}{2(1+d^2 q^2)q^2}$, asymptotic limits as $d \to 0$, $d \to \infty$, and $q \to \infty$, integration-by-parts identities, and refutations of positive lower bounds / boundedness below for $d = 0$ and finite $d$ (`EPL_clean.tex:250-284`).
- [`Papers/arxiv_2107_09342/AnyonNoncommutativeBounds.lean`](Papers/arxiv_2107_09342/AnyonNoncommutativeBounds.lean): Repaired radial uncertainty lower bound ($\Delta x^2 = \Delta y^2 \ge \frac{\lambda}{4 m^2} > 0$ for $\lambda > 0$, sharpened to $\frac{\lambda(1+2\lambda)}{4m^2}$ for $0 \le \lambda \le 1$), spinless radial infimum $\inf = 0$ at $\lambda = 0$, state-dependent Berry-curvature lower bound $((1/2)\langle F_{xy} \rangle_v)^2 \le \Delta x^2(v)\,\Delta y^2(v)$, unrestricted global non-radial infimum $\inf_{v \neq 0} \Delta x^2(v)\,\Delta y^2(v) = 0$, and standing-hypothesis non-vacuity (`standing_hypotheses_nonempty`).
- [`Papers/arxiv_2107_09342/AnyonEquationOfState.lean`](Papers/arxiv_2107_09342/AnyonEquationOfState.lean): Heuristic equation-of-state section (Eqs. (37)–(39), `EPL_clean.tex:370-388`): squared thermal de Broglie wavelength `thermalWavelengthSq`, 2D virial pressure ratio `virialPressureRatio`, zero-density ideal-gas limit `virialPressureRatio_tendsto_one`, and radial-state virial lower bound `virialPressureRatio_ideal_bound_of_radial`.
