# An Elementary Solution To Lambert's Problem (`arXiv:2105.11577v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Robert W. Easton, Rodney L. Anderson, and Martin W. Lo**, *"An Elementary Solution To Lambert's Problem"* (`arXiv:2105.11577v1`), built on the planar Kepler mechanics modules in `PaperLib.Dynamics.Kepler`. All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references are to the compiled text of `main.tex` (`arXiv:2105.11577v1`, up to `\end{document}`). Compiling counterexamples and verified repairs live in [`Errata.lean`](Papers/arxiv_2105_11577/Errata.lean).

1. **Section 2 circle-intersection upper bound (`main.tex:437`)**:
   - *Source text*: states the necessary and sufficient conditions for an ellipse with minimum radius $p/(1+e)$ and maximum radius $p/(1-e)$ (`main.tex:435–436`) to intersect circles of radii $1$ and $\gamma > 1$ as $p/(1+e) \le 1 \le \gamma \le p/(1+e)$, repeating $p/(1+e)$ on the right instead of $p/(1-e)$.
   - *Discrepancy & repair*: as literally printed, $p/(1+e) \le 1 < \gamma \le p/(1+e)$ is unsatisfiable for every $\gamma > 1$ (`erratum_circle_intersection_bounds_unsat`). The surrounding text (`main.tex:435–436, 444`) and Figure 2 (`main.tex:447–455`) specify the intended inequalities $p/(1+e) \le 1 < \gamma \le p/(1-e)$, formalized in `exists_conicRadius_eq_both_circles_iff_elliptic` and witnessed on the Figure 4 (`main.tex:512–520`) parameters in `repaired_circle_intersection_witness`.

2. **Section 3 angular momentum radial scaling (`main.tex:583`, Algorithm Step 2)**:
   - *Source text*: sets $P = R p$ and then writes $\sigma = \sqrt{\mu p}$ instead of $\sigma = \sqrt{\mu P} = \sqrt{\mu R p}$.
   - *Discrepancy & repair*: omitting $R$ conflicts with Step 4 (`main.tex:587`) whenever $R \neq 1$ (`erratum_angular_momentum_scale`, `erratum_angular_momentum_scale_witness`). Formalized with $\sigma = \sqrt{\mu R p}$ in `transferAngularMomentum` and verified against the Kepler ODE in `kepler_travelTime_eq_transferTime`.

3. **Appendix Eq. (22) angle symbol (`main.tex:1017`)**:
   - *Source text*: prints $\sin(\Delta\nu - \theta) = r(\theta)/s(\theta)$ immediately after Eq. (21) $\dot{r}(\theta) + r(\theta)i = s(\theta)e^{i(\Phi - \theta)}$ (`main.tex:1014`).
   - *Discrepancy & repair*: $\Delta\nu$ is a typographical substitution for the tangent angle $\Phi$ (`erratum_sin_delta_nu_counterexample`). The intended identity $\sin(\Phi - \theta) = r(\theta)/s(\theta)$ is proved in `sin_conicTangentAngle_sub`.

4. **Appendix Eqs. (23) & (27) `arcsin` quadrant and denominator (`main.tex:1020, 1034`)**:
   - *Source text*: writes $\Phi = \theta + \arcsin(r(\theta)/s(\theta))$ (Eq. (23), `main.tex:1020`) and $\Phi = \theta + \arcsin\bigl(1/\sqrt{\epsilon^2 \sin^2(\theta - \omega)/r^2(\theta) + 1}\bigr)$ (Eq. (27), `main.tex:1034`).
   - *Discrepancy & repair*: since $\arcsin$ takes values in $[-\pi/2, \pi/2]$, $\theta + \arcsin(r/s)$ holds when $\dot{r}(\theta) \ge 0$ (`conicTangentAngle_eq_add_arcsin`), whereas when $\dot{r}(\theta) < 0$ the tangent vector has negative radial component and $\Phi = \theta + \pi - \arcsin(r/s)$ (`erratum_tangent_angle_arcsin_quadrant`, `conicTangentAngle_eq_add_pi_sub_arcsin`). Uniformly across all quadrants, $\Phi(\theta) = \theta + \arccos(\dot{r}(\theta)/s(\theta))$ (`conicTangentAngle`). Furthermore, Eq. (27) (`main.tex:1034`) retains $\epsilon$ and replaces the factor $(1 + e\cos(\theta-\omega))^2 = (p/r(\theta))^2$ from Eq. (26) (`main.tex:1029`) by $r^2(\theta)$, which differs whenever $(1 + e\cos(\theta-\omega))^2 \neq r^2(\theta)$ (`erratum_tangent_angle_denom_counterexample`, repaired in `conicRadius_div_conicAngleSpeed`).

5. **Appendix Eq. (28) vis-viva factor of two (`main.tex:1043`)**:
   - *Source text*: defines $E = \mu(e^2 - 1)/(2p)$ (`main.tex:1038`) and writes $s(r, \theta) = \sqrt{2(E + \mu r^{-1})} = \sqrt{2\mu}\sqrt{[(e^2 - 1)/p] + r^{-1}}$.
   - *Discrepancy & repair*: expanding $2(E + \mu r^{-1}) = \mu\bigl((e^2 - 1)/p + 2r^{-1}\bigr)$ distributes a factor of $2$ onto $r^{-1}$ rather than onto $(e^2 - 1)/p$; the printed right-hand side vanishes on every circular orbit $e = 0, r = p$ (`erratum_visViva_factor_two_counterexample`). The repaired vis-viva formula $\sqrt{\mu((e^2 - 1)/p + 2r^{-1})}$ is formalized in `conicSpeed` and verified against `Dynamics.specificEnergy` and `‖v‖` in `norm_vel_eq_conicSpeed`.

### Additional Source Notes

- **Figure 6 (`main.tex:600–611`)**: The plotted travel-time curve for $\gamma = 1.524, \Delta\nu = \pi/6$ bends downward past a cusp at $\nu_1 = \pi - \Delta\nu = 150^\circ$ (consistent with `arccos` branch folding when $\nu_2 = \nu_1 + \Delta\nu > \pi$), whereas the exact Step-4 integral `transferTime` diverges monotonically to $+\infty$ as $\nu_1 \to \nu_{\max}^-$ (`tendsto_transferTime_atTop`, matching Figure 8 `main.tex:682–697`).
- **Minor notation slips**: `main.tex:600` writes `\Delta\nu_1` for `\Delta\nu`; `main.tex:1040` omits the position factor $q$ and writes $-\mu r^{_3}$ for $-\mu r^{-3} q$; `main.tex:1051` prints `(1, e_0, \omega_0)` before choosing $p_0$, generalized in `spiralParam`.

## Source & Attribution

- **Title**: *An elementary solution to Lambert's problem*
- **Author(s)**: Robert W. Easton, Rodney L. Anderson, Martin W. Lo
- **Copyright**: Copyright © 2021 California Institute of Technology. Government sponsorship acknowledged.
- **Source**: https://arxiv.org/abs/2105.11577 (`arXiv:2105.11577v1`, `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Correspondence

Every mathematical construction, equation, and claim in the compiled text of `main.tex` (up to `\end{document}`) is formalized under standard Lean axioms inside `namespace Papers.arxiv_2105_11577`:

- **Section 2 (Geometry Problem)**: exact circle-intersection equivalences for ellipses (`0 ≤ e < 1`) and parabolas/hyperbolas (`e ≥ 1`), the bijection $f : T(\gamma) \simeq T^*(\gamma)$ between parameter and cosine triangles (`ellipticTriangleCosineEquiv`, `ellipticInteriorCosineEquiv`), the characterization of the top boundary segment $c_2 = \gamma^{-1}(c_1 + 1) - 1$, the admissible inside-angle interval $[\nu_{\min}, \nu_{\max}]$ for $\mathrm{Oval}(\Delta\nu) \cap T^*(\gamma)$ on both $[-\pi, \pi]$ and $[0, 2\pi]$ (`cosineOval_mem_cosineTriangle_iff_mem_Icc`, `cosineOval_mem_cosineTriangle_iff_mem_Icc_two_pi`, `isAdmissibleEllipticAngle_iff_mem_Ioo`), rotated and rescaled transfer conics, and three-dimensional orbital-plane embedding (`exists_elliptic_transfer_conic3D`).
- **Sections 3–4 (Travel Times & Specific Travel-Time Solution)**: conservation of angular momentum and the travel-time integral (`kepler_travelTime_eq_integral`, `kepler_travelTime_eq_transferTime`), rotation invariance (`conicTravelTime_shift_omega`), constructive converse realization of unperturbed Kepler trajectories with full conserved orbital elements (`conic_kepler_trajectory_exists`, `transfer_kepler_trajectory_exists`, `elliptic_kepler_trajectory_exists`), continuity of `transferTime` on $[\nu_{\min}, \nu_{\max})$, divergence to $+\infty$ as $\nu_1 \to \nu_{\max}^-$, existence of elliptic Lambert transfers for every flight time $\tau > T_{\mathrm{par}}$ with $0 < e < 1$ and exact orbital-element invariants (`lambert_elliptic_solution_exists`, `lambert_elliptic_trajectory_exists`), and verified bounds for the Mars 2020 parameters (`mars2020_witness`). Numerical root-finding plots (`fzero` figures) are represented analytically via existence and convergence theorems plus verified parameter bounds.
- **Appendix (Velocity Changes at Patch Points)**: conic radial derivative, complex velocity factorization, repaired uniform tangent angle $\Phi(\theta) = \theta + \arccos(\dot{r}/s)$ together with branch-restricted $\arcsin$ formulas, orbital energy and repaired vis-viva speed (`norm_vel_eq_conicSpeed`), exact Kepler trajectory velocity matching (`kepler_velocity_eq_conicVelocityPolar`), impulsive patch $\Delta v$ (`patchDeltaV`, `norm_sq_patchDeltaV`), outward-spiral continuity (`conicPoint_spiral_patch`), spiral travel-time scaling (`spiral_conicTravelTime_scaling`), spiral patch-impulse scaling (`norm_patchDeltaV_spiral`), and Figure 10 (`main.tex:1054–1061`) / exact spiral witnesses.
- **Formalization notes**: minor typographical and sign-branch discrepancies in the preprint are recorded with compiling counterexamples and amended statements in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2105_11577/Errata.lean).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2105_11577/Defs.lean) | Conic radius, planar points, $T(\gamma)$, $T^*(\gamma)$, $f$, $f^{-1}$, $\mathrm{Oval}(\Delta\nu)$, transfer family $g(\nu_1)$ |
| [`Geometry.lean`](Papers/arxiv_2105_11577/Geometry.lean) | Section 2 circle-intersection conditions, $T(\gamma) \simeq T^*(\gamma)$, admissible angle interval, 2D/3D transfer solutions |
| [`TravelTime.lean`](Papers/arxiv_2105_11577/TravelTime.lean) | Sections 3–4 travel-time integral, Kepler ODE equivalence & converse trajectories, IVT Lambert solvability, Mars 2020 witness |
| [`PatchVelocity.lean`](Papers/arxiv_2105_11577/PatchVelocity.lean) | Appendix radial derivative, tangent angle, vis-viva speed, Kepler velocity match, patch $\Delta v$, outward spirals |
| [`Errata.lean`](Papers/arxiv_2105_11577/Errata.lean) | Compiling counterexamples for the discrepancies documented in `## Formalization Notes` |
