# Formalization of *Solitons: Kinks, Collisions and Breathers*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shivani Sickotra, *Solitons: Kinks, Collisions and Breathers*
(`arXiv:2103.12916v1`), covering 100% of the compiled mathematical definitions, derivations,
solutions, conservation laws, Bogomol'nyi bounds, Lorentz invariance, multi-kink collisions,
static and moving breathers, Frenkel–Kontorova discrete Sine–Gordon dynamics, and verified
formalization notes.

All declarations live strictly inside `namespace Papers.arxiv_2103_12916` and are re-exported
through `Papers/arxiv_2103_12916.lean`.

## Formalization Notes

Nine repairable local formula and sign discrepancies in `solitons_project_sickotra_arXiv.tex`
(`arXiv:2103.12916v1`) are documented in `## Formalization Notes`, each accompanied
by a formal counterexample and amended statement in `ErrataCounterexamples.lean`,
`MovingBreathers.lean`, and the corresponding section modules.

All entries below refer to the compiled LaTeX source
`solitons_project_sickotra_arXiv.tex` (`arXiv:2103.12916v1`).
Every discrepancy is a local, repairable formula or sign slip; each has both a formal
counterexample on the genuine carriers (under standard Lean axioms) and the amended result
proved in `Papers/arxiv_2103_12916/`.

1. **Section 4.1.2 (`solitons_project_sickotra_arXiv.tex:284`) — $\phi^4$ vacuum equation writes $V'$ instead of $V$**
   - **Compiled claim:** States that the vacua of the $\phi^4$ potential occur when
     $V(u_*) = -2u(1 - u^2) = 0$ and lists only the roots $u = \pm 1$.
   - **Discrepancy:** $-2u(1 - u^2)$ is $V'(u)$ rather than $V(u) = \frac{1}{2}(1 - u^2)^2$, and
     $V'(u) = 0$ has the additional root $u = 0$ where $V(0) = \frac{1}{2} \neq 0$.
   - **Formal counterexample:** `Papers.arxiv_2103_12916.erratum_phi4_vacuum_deriv`
     (`Papers/arxiv_2103_12916/ErrataCounterexamples.lean`).
   - **Amended result:** `Papers.arxiv_2103_12916.phi4Potential_eq_zero_iff`
     (`Papers/arxiv_2103_12916/Defs.lean`), characterizing $V(u) = 0 \iff u = -1 \lor u = 1$.

2. **Section 4.2.1, eq. (4.20) (`solitons_project_sickotra_arXiv.tex:406`) — Sign discrepancy in Sine–Gordon kink momentum**
   - **Compiled claim:** Evaluates the momentum (4.12), $P(t) = -\int_{-\infty}^{\infty} u_t u_x \, dx$,
     for the Sine–Gordon kink $u(x,t) = 4\arctan e^{\gamma(x - vt)}$ as $P_{\mathrm{sg}} = -8\gamma v$.
   - **Discrepancy:** Since $u_t = -v u_x$, the momentum density is $-u_t u_x = +v u_x^2$, giving
     $P_{\mathrm{sg}} = +8\gamma v$ (consistent with the $\phi^4$ momentum $P_{\phi^4} = +\frac{4}{3}\gamma v$
     in eq. (4.25), line 466, and the boosted static kink momentum $P = +\gamma v M$ in
     eq. (4.47), line 725). The negative sign in line 406 drops the leading minus
     sign in (4.12).
   - **Formal counterexample:** `Papers.arxiv_2103_12916.erratum_momsg_sign` and
     `Papers.arxiv_2103_12916.erratum_momsg_sign_half`
     (`Papers/arxiv_2103_12916/ErrataCounterexamples.lean`).
   - **Amended result:** `Papers.arxiv_2103_12916.totalMomentum_sgKink`
     (`Papers/arxiv_2103_12916/SingleKinks.lean`), proving $P_{\mathrm{sg}} = 8\gamma v$ for all
     $v \in (-1, 1)$ and $t \in \mathbb{R}$, along with $E_{\mathrm{sg}}^2 - P_{\mathrm{sg}}^2 = 64$
     in `Papers.arxiv_2103_12916.energy_sq_sub_momentum_sq_sgKink`.

3. **Section 4.2.1, eq. (4.22) (`solitons_project_sickotra_arXiv.tex:418`) — Missing $c^2$ factor in special-relativistic dispersion relation**
   - **Compiled claim:** Prints $E^2 - |P|^2 c^2 = m_0^2 c^2$ for arbitrary speed of light $c$.
   - **Discrepancy:** With $E = \gamma m_0 c^2$ and $P = \gamma m_0 v$, the right-hand side is
     $m_0^2 c^4$, not $m_0^2 c^2$ (they agree only when $c = 1$).
   - **Formal counterexample:** `Papers.arxiv_2103_12916.erratum_specialrel_c_pow`
     (`Papers/arxiv_2103_12916/ErrataCounterexamples.lean`), witnessed at $m_0 = 1, c = 2, v = 0$.
   - **Amended result:** `Papers.arxiv_2103_12916.relativistic_energy_momentum_sq`
     (`Papers/arxiv_2103_12916/ErrataCounterexamples.lean`), proving $E^2 - P^2 c^2 = m_0^2 c^4$
     for all $c > 0$ and $|v| < c$.

4. **Section 4.3.2 (`solitons_project_sickotra_arXiv.tex:602`) — Antiderivative of $(1 - u^2)^{-1}$ printed as $\tanh(u)$**
   - **Compiled claim:** States $\int \frac{1}{1 - u^2} \, du = \tanh(u)$ (missing the inverse,
     $\operatorname{artanh}(u) = \tanh^{-1}(u)$).
   - **Discrepancy:** $\frac{d}{du}\tanh(u) = \mathrm{sech}^2(u) \neq (1 - u^2)^{-1}$ for
     $u \in (-1, 1) \setminus \{0\}$.
   - **Formal counterexample:** `Papers.arxiv_2103_12916.erratum_phi4_static_integral`
     (`Papers/arxiv_2103_12916/ErrataCounterexamples.lean`), witnessed at $u = \frac{1}{2}$.
   - **Amended result:** `Papers.arxiv_2103_12916.hasDerivAt_artanh_formula`
     (`Papers/arxiv_2103_12916/ErrataCounterexamples.lean`), proving
     $\frac{d}{du}\left[\frac{1}{2}\ln\frac{1+u}{1-u}\right] = (1 - u^2)^{-1}$ on $(-1, 1)$, and
     `Papers.arxiv_2103_12916.isKink_staticPhi4Kink` (`Papers/arxiv_2103_12916/StaticAndBogomolnyi.lean`).

5. **Section 4.4 (`solitons_project_sickotra_arXiv.tex:653`) — Sign flip in Bogomol'nyi kink equality condition**
   - **Compiled claim:** States that when a kink field attains the Bogomol'nyi bound $E = M$, the
     discarded term $(u_x + F'(u))^2$ equals zero.
   - **Discrepancy:** In the preceding kink identity (line 642), the discarded square is
     $(u_x - F'(u))^2$; for a static kink $u_x = +F'(u) > 0$, so $(u_x + F'(u))^2 = 4u_x^2 > 0$.
   - **Formal counterexample:** `Papers.arxiv_2103_12916.erratum_bogomolnyi_kink_sign`
     (`Papers/arxiv_2103_12916/ErrataCounterexamples.lean`), showing $(u_x + F'(u))^2 = 16 \neq 0$
     at $x = 0$ for the static Sine–Gordon kink `staticSGKink 0`.
   - **Amended result:** `Papers.arxiv_2103_12916.bogomolnyi_kink_eq_iff`
     (`Papers/arxiv_2103_12916/StaticAndBogomolnyi.lean`), proving $E = M \iff u_t = 0 \land u_x = F'(u)$
     (and $u_t = 0 \land u_x = -F'(u)$ for antikinks in `bogomolnyi_antikink_eq_iff`).

6. **Section 5.1, eq. (5.3) (`solitons_project_sickotra_arXiv.tex:775`) — Incorrect transformed Sine–Gordon PDE for $\phi = \tan(u/4)$**
   - **Compiled claim:** Claims that under $\phi = \tan(u/4)$, the Sine–Gordon PDE transforms to
     $\phi_{tt} - \phi_{xx} - \phi \frac{1 - \phi^2}{(1 + \phi^2)^2} = 0$.
   - **Discrepancy:** Differentiating $u = 4\arctan\phi$ yields additional nonlinear gradient terms
     $-2\phi(\phi_t^2 - \phi_x^2)$ and an opposite sign on the potential term; the exact transformed
     PDE is $(1 + \phi^2)(\phi_{tt} - \phi_{xx}) - 2\phi(\phi_t^2 - \phi_x^2) + \phi(1 - \phi^2) = 0$
     (which is the equation that actually produces eq. (5.4), line 792). Note also the
     related typographical slips in lines 780 ($\tan^2\phi$ for $\phi^2$) and 788 ($2FG_t/G^3$
     missing the square on $G_t$).
   - **Formal counterexample:** `Papers.arxiv_2103_12916.erratum_transformed_sg_pde`
     (`Papers/arxiv_2103_12916/ErrataCounterexamples.lean`), evaluating the printed left-hand side
     on the static Sine–Gordon kink $\phi(x, t) = e^x$ at $(0, 0)$ to obtain $-1 \neq 0$.
   - **Amended result:** `Papers.arxiv_2103_12916.transformed_sg_pde_kink_zero`
     (`Papers/arxiv_2103_12916/ErrataCounterexamples.lean`) and
     `Papers.arxiv_2103_12916.isSineGordonSolOn_sgSeparatedAnsatz`
     (`Papers/arxiv_2103_12916/MultiKinksAndCollisions.lean`), deriving eq. (5.4) and the
     Sine–Gordon PDE rigorously from the corrected transformation.

7. **Section 5.1.1 (`solitons_project_sickotra_arXiv.tex:854`) — Missing square on $v$ in intermediate kink–kink $F(x), G(t)$ formulas**
   - **Compiled claim:** Writes $F(x) = \sinh(x / (1 - v)^{1/2})$ and
     $G(t) = v^{-1}\cosh(v t / (1 - v)^{1/2})$ with $(1 - v)^{1/2}$ instead of $(1 - v^2)^{1/2}$
     (before substituting the correct $\gamma = (1 - v^2)^{-1/2}$ in eq. (5.10), line 858).
   - **Discrepancy:** For $v \in (0, 1)$, $u_{\mathrm{bad}}(x, t) = 4\arctan(F(x)/G(t))$ with
     $(1 - v)^{1/2}$ fails to solve the Sine–Gordon PDE.
   - **Formal counterexample:** `Papers.arxiv_2103_12916.erratum_kinkkink_gamma_factor`
     (`Papers/arxiv_2103_12916/ErrataCounterexamples.lean`), proving $\neg\,\mathrm{IsSineGordonSol}(u_{\mathrm{bad}})$
     at $v = \frac{1}{2}$.
   - **Amended result:** `Papers.arxiv_2103_12916.isSineGordonSol_sgKinkKink`
     (`Papers/arxiv_2103_12916/MultiKinksAndCollisions.lean`), verifying eq. (5.10) with
     $\gamma = (1 - v^2)^{-1/2}$.

8. **Section 5.2.2, eqs. (5.24)–(5.26) (`solitons_project_sickotra_arXiv.tex:1069, 1075, 1080`) — Inconsistent intermediate equalities $E_B = 2M\gamma$, $E_{\mathrm{bind}} = 2M - E_B$, and $P_B = 2M\gamma v$**
   - **Compiled claims:** With $M = 8$ (the static SG kink rest mass), prints:
     (a) $E_B = 2M\gamma = 16\gamma\sqrt{1 - \omega^2}$ (line 1069),
     (b) $E_{\mathrm{bind}} = 2M - E_B = 16\gamma(1 - \sqrt{1 - \omega^2})$ (line 1075), and
     (c) $P_B = 2M\gamma v = 16\gamma v\sqrt{1 - \omega^2}$ (line 1080).
   - **Discrepancy:** Since $2M = 16$, $2M\gamma = 16\gamma$ strictly exceeds the true moving
     breather energy $E_B = 16\gamma\sqrt{1 - \omega^2}$ whenever $\omega \in (-1, 1) \setminus \{0\}$;
     similarly $2M\gamma v \neq 16\gamma v\sqrt{1 - \omega^2}$ whenever $\omega \neq 0, v \neq 0$;
     and the binding energy $16\gamma(1 - \sqrt{1 - \omega^2})$ equals the boosted free-pair energy
     minus the breather energy, $2M\gamma - E_B$, not the unboosted $2M - E_B$ when $v \neq 0$.
   - **Formal counterexamples:** `Papers.arxiv_2103_12916.erratum_breather_energy_two_M_gamma`,
     `Papers.arxiv_2103_12916.erratum_breather_binding_unboosted`, and
     `Papers.arxiv_2103_12916.erratum_breather_momentum_two_M_gamma_v`
     (`Papers/arxiv_2103_12916/MovingBreathers.lean`).
   - **Amended results:** `Papers.arxiv_2103_12916.totalEnergy_movingSGBreather`,
     `Papers.arxiv_2103_12916.totalMomentum_movingSGBreather`, and
     `Papers.arxiv_2103_12916.movingSGBreather_binding_energy_eq`
     (`Papers/arxiv_2103_12916/MovingBreathers.lean`), proving the exact field-theoretic identities
     $E_B = 16\gamma\sqrt{1 - \omega^2}$, $P_B = 16\gamma v\sqrt{1 - \omega^2}$, and
     $2 E_{\mathrm{kink}}(v) - E_B = 16\gamma(1 - \sqrt{1 - \omega^2})$.

9. **Section 6.3 (`solitons_project_sickotra_arXiv.tex:1165`) — Cutoff frequency inequality writes $\omega_\pi > \sqrt{1 + 4/h^2}$**
   - **Compiled claim:** Writes "When the frequency $\omega_\pi > \sqrt{1 + 4/h^2}$, the excitations
     are now classed as nonlinear".
   - **Discrepancy:** By definition (line 1162), $\omega_\pi = \sqrt{1 + 4/h^2}$, so
     $\omega_\pi > \sqrt{1 + 4/h^2}$ is always false; the intended condition is $\omega > \omega_\pi$.
   - **Formal counterexample:** `Papers.arxiv_2103_12916.erratum_phonon_cutoff_ineq`
     (`Papers/arxiv_2103_12916/ErrataCounterexamples.lean`).
   - **Amended result:** `Papers.arxiv_2103_12916.discretePhononFreq_pi` and
     `Papers.arxiv_2103_12916.discretePhononFreq_mem_band`
     (`Papers/arxiv_2103_12916/DiscreteSG.lean`).

## Source & Attribution

- **Title**: *Solitons: Kinks, Collisions and Breathers*
- **Author(s)**: Shivani Sickotra
- **Copyright**: Copyright © 2021 Shivani Sickotra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.12916 (`arXiv:2103.12916v1`); arXiv nlin.PS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Sections | Content |
|---|---|---|
| `Papers/arxiv_2103_12916/Defs.lean` | §§2, 3, 4.1–4.2, 4.5, 5.1.1 | Nonlinear Klein–Gordon, Sine–Gordon, and $\phi^4$ potentials, vacua, classical PDE predicates, kink/antikink boundaries, reflection, energy/momentum/topological charge, Lorentz factor and boost |
| `Papers/arxiv_2103_12916/Basic.lean` | §§2, 3.1, 4.1 | Vacuum solutions, linearised SG phonon dispersion $\omega_\kappa^2 = 1 + \kappa^2$, reflection symmetry ($u_K(-x,t)$ is an antikink), Lorentz factor calculus, hyperbolic integrals (`sech`, `sech²`, `sech⁴`) |
| `Papers/arxiv_2103_12916/SingleKinks.lean` | §§4.1.1–4.1.2, 4.2.1–4.2.2 | Travelling Sine–Gordon and $\phi^4$ kinks and antikinks, right-triangle identity, kinetic/gradient/potential energy splits, total energy ($8\gamma$ and $\frac{4}{3}\gamma$), momentum ($8\gamma v$ and $\frac{4}{3}\gamma v$), relativistic dispersion $E^2 - P^2 = m_0^2$ |
| `Papers/arxiv_2103_12916/ConservationAndLorentz.lean` | §§4.2, 4.3, 4.5 | General energy and momentum conservation laws for nonlinear Klein–Gordon solutions, static first integral $\frac{1}{2} u_x^2 = V(u)$, Lorentz invariance of Klein–Gordon PDE, boosted static energy ($E = \gamma M$), momentum ($P = \gamma v M$), and low-velocity expansion $\gamma = 1 + \frac{1}{2} v^2 + O(v^4)$ |
| `Papers/arxiv_2103_12916/StaticAndBogomolnyi.lean` | §§4.3.1–4.3.2, 4.4 | Static Sine–Gordon and $\phi^4$ kinks/antikinks and energy densities $u_x^2$, Bogomol'nyi superpotential $F(u) = \int_{u_0}^u \sqrt{2V(w)}\,dw$, Bogomol'nyi energy lower bound $E \ge M$ and equality characterization for kinks and antikinks, exact masses $M_{\mathrm{SG}} = 8$ and $M_{\phi^4} = \frac{4}{3}$ |
| `Papers/arxiv_2103_12916/MultiKinksAndCollisions.lean` | §§5.1, 5.1.1, 5.1.2 | Separation-of-variables ansatz $u = 4\arctan(F(x)/G(t))$, corrected transformed PDE and ODE system, kink–kink collision solution, topological charge $N = 2$, global SG Bogomol'nyi bound $E \ge 8|N|$ and strict bound $E > 16$, kink–antikink collision solution ($N = 0$, $x$-even, $t$-odd, $t \to 0^\pm$ limits $\pm 2\pi$), interaction forces and energies |
| `Papers/arxiv_2103_12916/Breathers.lean` | §5.2.1 | Breather ODE reduction, static Sine–Gordon breather solution, time periodicity $T = 2\pi/\omega$, amplitude $4\arctan(\sqrt{1-\omega^2}/\omega)$, vanishing cases, spatial decay and $N = 0$, conserved total energy $E = 16\sqrt{1-\omega^2}$ and zero momentum $P = 0$ |
| `Papers/arxiv_2103_12916/MovingBreathersBounds.lean` | §5.2.2 | Uniform hyperbolic spatial decay bounds (`sech`, `sech²`) and `C¹` stress-energy tensor regularity for static breathers along tilted space-time slices |
| `Papers/arxiv_2103_12916/MovingBreathers.lean` | §5.2.2 | Lorentz-boosted moving Sine–Gordon breather, PDE verification, genuine field-theoretic total energy $E_B = 16\gamma\sqrt{1-\omega^2}$ and momentum $P_B = 16\gamma v\sqrt{1-\omega^2}$ via tilted-slice stress-energy conservation, invariant $E_B^2 - P_B^2 = M_B^2$, positive binding energy $2 E_{\mathrm{kink}}(v) - E_B = 16\gamma(1-\sqrt{1-\omega^2})$, and §5.2.2 formalization notes refutations |
| `Papers/arxiv_2103_12916/DiscreteSG.lean` | §§6.2–6.4 | Frenkel–Kontorova crystal lattice Hamiltonian, Hamilton's equations and discrete Sine–Gordon equation, continuum limit $h \to 0$, discrete phonon dispersion $\omega_\kappa^2 = 1 + \frac{4}{h^2}\sin^2(\kappa/2)$, phonon band $[1, \sqrt{1+4/h^2}]$, periodicity, long-wave limit, and discrete breather stability bound $\frac{1}{3}\omega_\pi < 1 \iff h > \frac{\sqrt{2}}{2}$ |
| `Papers/arxiv_2103_12916/ErrataCounterexamples.lean` | §§4–6 formalization notes | Formal counterexamples and adjusted formulations for compiled formula and sign discrepancies in `solitons_project_sickotra_arXiv.tex` (see `## Formalization Notes`) |

## Main Source-to-Lean Correspondence

| Paper section / equation | Lean declaration (`Papers.arxiv_2103_12916.*`) |
|---|---|
| §2, eq. (2.1) (vacuum solutions) | `isKleinGordonSol_const_vacuum` |
| §3, eq. (3.1) (SG vacua $2\pi n$) | `sgPotential_eq_zero_iff`, `isSineGordonSol_const_two_pi_mul_int` |
| §3.1, eq. (3.3) ($\omega_\kappa^2 = 1 + \kappa^2$) | `linearizedSG_planeWave_iff` |
| §4.1 (reflection $u_{\bar{K}}(x,t) = u_K(-x,t)$) | `IsKink.reflectX`, `isAntikink_reflectX_iff` |
| §4.1.1, eq. (4.3) (SG kink) | `isSineGordonSol_sgKink`, `isKink_sgKink`, `isAntikink_sgAntikink` |
| §4.1.2, eq. (4.9) ($\phi^4$ kink) | `isPhi4Sol_phi4Kink`, `isKink_phi4Kink`, `isAntikink_phi4Antikink` |
| §4.2, eqs. (4.11)–(4.12) (conservation) | `totalEnergy_eq_of_isKleinGordonSol`, `totalMomentum_eq_of_isKleinGordonSol` |
| §4.2.1, eqs. (4.16)–(4.21) (SG $E, P$) | `sgKink_kinetic_energy`, `sgKink_gradient_energy`, `sgKink_potential_energy`, `totalEnergy_sgKink`, `totalMomentum_sgKink`, `energy_sq_sub_momentum_sq_sgKink` |
| §4.2.2, eqs. (4.24)–(4.26) ($\phi^4$ $E, P$) | `totalEnergy_phi4Kink`, `totalMomentum_phi4Kink`, `energy_sq_sub_momentum_sq_phi4Kink` |
| §4.3, eqs. (4.27)–(4.29) (static ODE) | `isKleinGordonSol_static_iff`, `static_first_integral`, `isKink_staticSGKink`, `isKink_staticPhi4Kink` |
| §4.4, eqs. (4.37)–(4.40) (Bogomol'nyi) | `bogomolnyi_kink_bound`, `bogomolnyi_kink_eq_iff`, `bogomolnyi_antikink_bound`, `bogomolnyi_antikink_eq_iff`, `bogomolnyi_mass_sgPotential`, `bogomolnyi_mass_phi4Potential` |
| §4.5, eqs. (4.41)–(4.49) (Lorentz) | `isKleinGordonSol_lorentzBoost_iff`, `integrable_energyDensity_lorentzBoost_static`, `integrable_momentumDensity_lorentzBoost_static`, `totalEnergy_lorentzBoost_static`, `totalMomentum_lorentzBoost_static`, `energy_sq_sub_momentum_sq_lorentzBoost_static`, `lorentzBoost_static_phi4_witness`, `lorentzGamma_sub_quad_nonneg`, `lorentzGamma_sub_quad_le` |
| §5.1, eqs. (5.1), (5.4), (5.9) | `isSineGordonSolOn_sgSeparatedAnsatz`, `sgSeparated_ode_system_isSineGordonSolOn` |
| §5.1.1, eqs. (5.10)–(5.12) (kink–kink) | `isSineGordonSol_sgKinkKink`, `topologicalCharge_sgKinkKink_of_pos`, `sg_bogomolnyi_bound_topologicalCharge`, `sixteen_lt_totalEnergy_sgKinkKink` |
| §5.1.2, eq. (5.14) (kink–antikink) | `isSineGordonSolOn_sgKinkAntikink`, `topologicalCharge_sgKinkAntikink`, `tendsto_sgKinkAntikink_t_zero_right`, `tendsto_sgKinkAntikink_t_zero_left` |
| §5.2.1, eq. (5.22) (static breather) | `isSineGordonSol_sgBreather`, `topologicalCharge_sgBreather`, `totalEnergy_sgBreather`, `totalMomentum_sgBreather` |
| §5.2.2, eqs. (5.23)–(5.26) (moving breather) | `isSineGordonSol_movingSGBreather`, `totalEnergy_movingSGBreather`, `totalMomentum_movingSGBreather`, `energy_sq_sub_momentum_sq_movingSGBreather`, `movingSGBreather_binding_energy_eq`, `movingSGBreather_binding_energy_pos` |
| §6.2, eqs. (6.3)–(6.6) (Frenkel–Kontorova) | `discreteSG_at_site_of_hamiltonEquations`, `isDiscreteSGSol_of_hamiltonEquations`, `isDiscreteSGSol_of_hamiltonEquations_witness`, `tendsto_discreteSG_residual_zero_of_isSineGordonSol` |
| §6.3, eqs. (6.8)–(6.9) (phonons) | `discrete_sg_dispersion_iff`, `discretePhononFreq_mem_band`, `tendsto_discretePhononFreq_sq_longWave` |
| §6.4, eqs. (6.12)–(6.13) (discrete breathers) | `discrete_breather_discreteness_bound`, `lt_of_discrete_breather_band` |
