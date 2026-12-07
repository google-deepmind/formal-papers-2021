# `arXiv:2106.02095v1`: The non-Kerr black hole with acceleration

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Usman A. Gillani, Rehana Rahim, and Khalid Saifullah, *The non-Kerr black
hole with acceleration*, `arXiv:2106.02095v1` (`ThermoAccNkerr_v10.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This note records compiled mathematical and typographical discrepancies identified during the
formalization of Usman A. Gillani, Rehana Rahim, and Khalid Saifullah, *The non-Kerr black hole
with acceleration*, `arXiv:2106.02095v1` (`ThermoAccNkerr_v10.tex`).
All discrepancies below are minor repairable typographical or algebraic slips whose intended
mathematical corrections are formally proved in `Papers/arxiv_2106_02095/` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), and each printed discrepancy is accompanied
by a formal counterexample or separating interval witness on non-degenerate physical exterior or
horizon parameters in `Papers/arxiv_2106_02095/Errata.lean` or `NumericalTables.lean` (and
`Defs.lean`).

### 1. Zero-Acceleration Limit of the Sec. 2.1 Charged Metric vs. Eq. (1.1) (`ThermoAccNkerr_v10.tex:171`)

* **Compiled claim**: Section 2.1 (`ThermoAccNkerr_v10.tex:171`) states that setting $\alpha = 0$
  in the unnumbered charged accelerating non-Kerr metric of Section 2.1
  (`ThermoAccNkerr_v10.tex:163--170`) recovers the charged non-Kerr metric Eq. (1.1) from
  Section 1 (`ThermoAccNkerr_v10.tex:99--113`).
* **Note**: At $\alpha = 0$, the Section 2.1 metric (`metricMatrix M a q 0 ε r θ`) agrees with
  Eq. (1.1) (`chargedNonKerr23aMatrix M a q ε r θ`) on all components other than $g_{\phi\phi}$
  (`metricMatrix_accel_zero_eq_23a_off_phi_phi`), because the Section 2.1 metric leaves the
  $P(r^2 + a^2)^2 \sin^2\theta / \rho^2$ term unmultiplied by $(1 + h)$ while multiplying
  $-Q a^2 \sin^4\theta / \rho^2$ by $(1 + h)$, whereas Eq. (1.1) splits $(1 + h)$ differently in
  $g_{\phi\phi}$. Thus the two $g_{\phi\phi}$ entries differ by
  $-h(r,\theta) a^2 \sin^4\theta (2 r^2 + a^2(1 + \cos^2\theta)) / \rho^2$ whenever
  $M, a, \varepsilon, r, \sin\theta \ne 0$.
* **Formalization & repair**: Exact difference and counterexamples in `exteriorDomain` are proved in
  `Papers.arxiv_2106_02095.metricMatrix_accel_zero_phi_phi_sub_23a`,
  `metricMatrix_accel_zero_ne_23a_phi_phi`, `exterior_accel_zero_ne_23a_phi_phi`,
  `metricMatrix_accel_zero_ne_23a_witness`, and `metricMatrix_accel_zero_ne_23a_matrix_witness`.
  Setting both $\alpha = 0$ and $\varepsilon = 0$ recovers the Kerr--Newman metric on both forms
  (`metricMatrix_deform_zero`, `chargedNonKerr23aMatrix_deform_zero`). Notice also that
  Section 4's non-accelerating angular velocity Eq. (4.2) uses the $\alpha = 0, q = 0$ limit of
  the Section 2.1 metric, not Eq. (1.1) (`omegaSource310a_witness`).

### 2. Inverse Radial Component and Horizon Equations (2.1) and (2.2) (`ThermoAccNkerr_v10.tex:181,186`)

* **Compiled claims**: Equations (2.1) (`ThermoAccNkerr_v10.tex:181`) and (2.2)
  (`ThermoAccNkerr_v10.tex:186`) print the event-horizon equation $g^{rr} = 0$ as
  `[Q(1 - α² r²) + a² h sin² θ] / (ρ² Ω²) = 0` and
  `[(a² + q² - 2Mr + r²)(1 - α² r²) + a² h sin² θ] / (ρ² Ω²) = 0`, respectively.
* **Note**: Because $Q = (a^2 + q^2 - 2Mr + r^2)(1 - \alpha^2 r^2)$ (Eq. (1.7),
  `ThermoAccNkerr_v10.tex:139`), Eq. (2.1) doubles the $(1 - \alpha^2 r^2)$ factor. Moreover, the
  exact inverse radial metric component of the Section 2.1 metric is
  $g^{rr} = 1 / g_{rr} = (Q + a^2 h \sin^2\theta)\Omega^2 / (\rho^2(1 + h))$
  (`metricMatrix_inv_rr`, `metricInvMatrix_rr`), so both Eq. (2.1) and Eq. (2.2) invert the
  $\Omega^2 / (1 + h)$ prefactor into $1 / \Omega^2$.
* **Formalization & repair**: `Papers.arxiv_2106_02095.metricInvMatrix_rr_eq_zero_iff` proves that
  $g^{rr} = 0$ is equivalent to `horizonFn M a q α ε r θ = 0` (`Q + a² h sin² θ = 0`).
  `eq24LHS` and `eq24aLHS` formalize the printed left-hand sides;
  `eq24LHS_ne_metricMatrix_inv_rr_witness` and `eq24aLHS_ne_metricMatrix_inv_rr_witness` refute
  equality with `(metricMatrix ...)⁻¹ 1 1` on regular exterior points; and
  `eq24LHS_root_mismatch` / `eq24LHS_root_mismatch_witness` exhibit an explicit black-hole
  horizon root where `g^{rr} = 0` (`horizonFn = 0`) while `eq24LHS ≠ 0` (whereas `eq24aLHS = 0`
  still matches `horizonFn = 0` away from $\rho^2 = 0$ and $\Omega = 0$, `eq24aLHS_eq_zero_iff`).

### 3. $t$-$r$ Sector Surface-Gravity Formula Eqs. (3.1)--(3.4) (`ThermoAccNkerr_v10.tex:370,375,382`)

* **Compiled claim**: Between Eq. (3.1) (`ThermoAccNkerr_v10.tex:370`) and Eq. (3.4)
  (`ThermoAccNkerr_v10.tex:389--392`), line 370 omits the function $W$ after $\partial / \partial x^b$,
  and Eq. (3.3) (`ThermoAccNkerr_v10.tex:382`) places $\sin^2\theta$ outside the closing right
  bracket `\right]` of the polar factor inside $W(r,\theta)$ rather than inside the
  $a^2 P \sin^2\theta$ term.
* **Formalization & repair**: `Papers/arxiv_2106_02095/Errata.lean` (`trSectorWSource382`,
  `trSectorWSource382_def`) formalizes the literal `ThermoAccNkerr_v10.tex:382` formula;
  `trSectorWSource382_ne_trSectorW` and `trSectorWSource382_ne_trSectorW_witness` prove its
  disagreement with `trSectorW` at non-equatorial exterior points ($\theta = \pi / 3$); and
  `tendsto_trSectorPrefactor_mul_deriv_trSectorWSource382` and
  `exists_horizon_tendsto_trSectorWSource382_ne_surfaceGravity` prove that on a physical
  non-equatorial horizon ($M = 1, a = 1/2, q = 0, \alpha = 0, \varepsilon = 1/2, \theta = \pi/3$)
  the printed weight yields a limit strictly smaller than `surfaceGravity`. The corrected $t$-$r$
  sector expression `trSectorW` and horizon limit `tendsto_surfaceGravity_of_metricMatrix` in
  `Papers/arxiv_2106_02095/Thermodynamics.lean` restore Eq. (3.4) (`surfaceGravity_eq`).

### 4. Extraneous $P$ Factor in Angular Velocity and Horizon Area Eqs. (3.7), (3.9), (3.17), and (3.18) (`ThermoAccNkerr_v10.tex:410,418,480,488`)

* **Compiled claims**: Equations (3.7) (`ThermoAccNkerr_v10.tex:410`), (3.9)
  (`ThermoAccNkerr_v10.tex:418`), (3.17) (`ThermoAccNkerr_v10.tex:480`), and (3.18)
  (`ThermoAccNkerr_v10.tex:488`) factor $P$ outside $(r_+^2 + a^2) - Q$, printing
  $P[(r_+^2 + a^2) - Q]$ instead of $P(r_+^2 + a^2) - Q$.
* **Note**: Computing $\omega_+ = -g_{t\phi} / g_{\phi\phi}$ from the Section 2.1 metric and
  $A = 4\pi a / \omega_+$ gives $[P(r_+^2 + a^2) - Q]$, as also confirmed by the printed entropy
  formulas $S = A/4$ in Eqs. (3.10) and (3.19) (`ThermoAccNkerr_v10.tex:423,492`), which correctly
  keep $P$ inside the bracket (`bhEntropy_matches_corrected_area_div_four`). Note that at the
  equatorial plane $\theta = \pi / 2$ used for Fig. 8, Fig. 10, and Table 1, $\cos\theta = 0$
  gives $P = 1$, so the discrepancy vanishes there.
* **Formalization & repair**: Corrected identities are proved in `angularVelocity_eq`,
  `horizonArea_eq_horizonAreaExpr`, `unchargedAngularVelocity_eq`, and `unchargedHorizonArea_eq`.
  Counterexamples off the equatorial plane ($\theta = \pi / 3$) in `exteriorDomain` for both
  charged and uncharged parameters are proved in `omegaSource43_ne_angularVelocity`,
  `areaSource418_ne_horizonArea`, and `omegaSource43_and_areaSource418_ne_witness`.

### 5. Omitted $P$ Factor in Electrostatic Potential Eq. (3.13) (`ThermoAccNkerr_v10.tex:444`)

* **Compiled claim**: Equation (3.13) (`ThermoAccNkerr_v10.tex:444`) computes
  $\varphi_+ = 4\pi q r_+ / A$ with $[(r_+^2 + a^2) - Q](1 + h)$ in the numerator and
  $(r_+^2 + a^2)^2 - Q a^2 \sin^2\theta (1 + h)$ in the denominator, dropping $P$ from both.
* **Formalization & repair**: `electrostaticPotential_eq` derives the true formula with
  $P(r_+^2 + a^2) - Q$ in the numerator and $P(r_+^2 + a^2)^2$ in the denominator;
  `phiSource45_ne_electrostaticPotential` and `phiSource45_ne_electrostaticPotential_witness` prove
  the non-equatorial discrepancy in `exteriorDomain`.

### 6. First-Law Substituted Coefficients Eqs. (3.14), (3.20), and (4.5)--(4.6) (`ThermoAccNkerr_v10.tex:449--453,524--525,563,566--567`)

* **Compiled claims**: Equations (3.14) (`ThermoAccNkerr_v10.tex:449--453`) and (3.20)
  (`ThermoAccNkerr_v10.tex:524--525`) substitute $\kappa_+$, $\omega_+$, $\varphi_+$ into Eq. (3.11)
  ($dm = (\kappa_+ / 8\pi)\,dA + \omega_+\,dJ + \varphi_+\,dq$), printing $-2\alpha r_+$ in place of
  $-2\alpha^2 r_+$ and $a^2 \epsilon M$ in place of $a^2 \epsilon M^3$ in the $dA$ coefficient, and
  carrying forward the `omegaSource43` and `phiSource45` typos in the $dJ$ and $dq$ coefficients.
  Section 4's non-accelerating first law additionally writes $\kappa_h$ in Eq. (4.5)
  (`ThermoAccNkerr_v10.tex:563`) and $a^2 \epsilon M$ in the substituted first-law equation
  following Eq. (4.5) (`ThermoAccNkerr_v10.tex:566--567`).
* **Formalization & repair**: `firstLaw_substitution_eq`, `firstLaw_substitution_charge_zero`, and
  `nonAccFirstLaw_substitution_eq` verify the exact substituted coefficients; `firstLawDACoeffSource`
  and `firstLaw_coeffs_ne_exact_witness` prove discrepancies across all three coefficients ($dA$,
  $dJ$, $dq$).

### 7. Non-Accelerating Non-Kerr Formulas in Section 4, Eqs. (4.1)--(4.6) (`ThermoAccNkerr_v10.tex:534,537,542,547,550,553,566--567`)

* **Compiled claims**: In Section 4 ($\alpha = 0, q = 0$):
  1. Eq. (4.1) (`ThermoAccNkerr_v10.tex:534`) prints $a^2 \epsilon M$ instead of $a^2 \epsilon M^3$
     in $\kappa_+$.
  2. The unnumbered Hawking temperature formula (`ThermoAccNkerr_v10.tex:537`) prints
     $1 / (2\pi(1 + h)\rho^2)$ instead of $1 / (4\pi(1 + h)\rho^2)$ (alongside $a^2 \epsilon M$) in
     $T = \kappa_+ / (2\pi)$. Consequently, Fig. 11 (`NAcctemp.pdf`, `ThermoAccNkerr_v10.tex:542`)
     plots the $2\pi$-denominator curve ($T \approx 0.0015$ at $M = 50$), which is roughly twice
     the true $4\pi$-denominator value ($T \approx 0.0007490$ at $M = 50$). (Numerical
     discrepancies in Table 2 itself are recorded separately in Section 8.)
  3. Eq. (4.2) (`ThermoAccNkerr_v10.tex:547`), together with the repaired area Eq. (4.3), entropy
     Eq. (4.4), and substituted first-law formula (`ThermoAccNkerr_v10.tex:550,553,566--567`;
     `nonAccHorizonArea_eq`, `nonAccBhEntropy_eq`, `nonAccFirstLaw_substitution_eq`), corresponds
     to the $\alpha = 0, q = 0$ limit of `metricMatrix` (the Section 2.1 unnumbered metric) rather
     than the reference non-Kerr metric Eq. (1.1) cited on line 531.
  4. Eqs. (4.3) and (4.4) (`ThermoAccNkerr_v10.tex:550,553`) omit the outer parentheses around the
     numerators of $A$ and $S$, printing
     `[4π(r_+² + a²)² - a² sin²θ (a² - 2Mr_+ + r_+²)(1 + h)] / [...]` and
     `[π(r_+² + a²)² - a² sin²θ (a² - 2Mr_+ + r_+²)(1 + h)] / [...]` instead of
     `4π[(r_+² + a²)² - ...] / [...]` and `π[(r_+² + a²)² - ...] / [...]`.
* **Formalization & repair**: Corrected identities are proved in `nonAccSurfaceGravity_eq`,
  `nonAccHawkingTemp_eq`, `nonAccAngularVelocity_eq`, `nonAccHorizonArea_eq`, and
  `nonAccBhEntropy_eq`; counterexamples and exact algebraic ratios are proved in
  `tempSource537_eq_two_mul`, `kappaSource39a_and_tempSource537_ne_witness`,
  `omegaSource310a_eq_angularVelocity`, `omegaSource310a_ne_23a`, `omegaSource310a_witness`,
  `areaSource550_ne_horizonArea`, `entropySource553_ne_bhEntropy`, and
  `areaSource550_and_entropySource553_witness`.

### 8. Numerical Table 2 Entries (`ThermoAccNkerr_v10.tex:570--586`)

* **Compiled claims**: Table 2 (`ThermoAccNkerr_v10.tex:570--586`) tabulates equatorial Hawking
  temperatures ($a = 1/2, \varepsilon = 1/2, \theta = \pi/2$) across $M \in \{30, 35, 40, 45, 50\}$
  for three columns: ($\alpha = 1/100, q = 1/2$), ($\alpha = 1/100, q = 0$), and
  ($\alpha = 0, q = 0$).
* **Note**: Formal interval evaluation of `hawkingTemp` on the unique physical outer horizons
  (`Papers/arxiv_2106_02095/NumericalTables.lean`) reveals numerical discrepancies across all three
  columns:
  1. **Column 3 ($\alpha = 0, q = 0$)**: Exact evaluations give approximately
     $(0.0012482, 0.0010699, 0.0009362, 0.0008322, 0.0007490)$ (`table2_nonAcc_rows`) versus
     printed $(0.0012566, 0.0010770, 0.0009362, 0.0008203, 0.0007489)$. `M = 30, 35, 45` diverge
     well beyond rounding (`table2_col3_discrepancy_witness`: $T_{30} < 0.00125 < 0.0012566$,
     $T_{35} < 0.001071 < 0.0010770$, and $0.0008203 < 0.000830 < T_{45}$); `M = 40` agrees; and
     `M = 50` printed $0.0007489$ lies just below exact $0.00074896$
     ($T_{50} \in (0.00074885, 0.00074910)$).
  2. **Columns 1--2 ($\alpha = 1/100$, $q = 1/2$ vs. $q = 0$)**: Every printed entry diverges from
     exact evaluation (`table2_accel_rows`, `table2_cols1_2_discrepancy_witness`):
     - $M = 30$: exact $T \in (0.00079, 0.00081)$ ($\approx 0.0007990, 0.0007989$) vs. printed
       $(0.0006498, 0.0002727)$;
     - $M = 35$: exact $T \in (0.00054, 0.00056)$ ($\approx 0.0005458, 0.0005457$) vs. printed
       $(0.0003953, 0.0000304)$;
     - $M = 40$: exact $T_c \in (0.0003370, 0.0003390)$, $T_u \in (0.000335, 0.000339)$
       ($\approx 0.0003371$) vs. printed $(0.0003367, 0.0000324)$;
     - $M = 45$: exact $0.000157 < T_u < T_c < 0.000160$ ($\approx 0.00015818 < 0.00015822$) vs.
       printed $(0.0003016, 0.0003369)$, which additionally reverses the true ordering
       $T(q = 0) < T(q = 1/2)$;
     - $M = 50$ (upper root $r_2 \in (100.08, 100.09)$): exact $T \in (-0.0000033, -0.0000020)$
       ($\approx -0.0000026$) vs. printed $(-0.0000036, -0.0000264)$.
* **Formalization & repair**: `table2_nonAcc_rows`, `table2_col3_discrepancy_witness`,
  `table2_accel_rows`, and `table2_cols1_2_discrepancy_witness` prove exact Hawking temperature
  brackets and strict separation from the misprinted entries across all rows.

## Source & Attribution

- **Title**: *The non-Kerr black hole with acceleration*
- **Author(s)**: Usman A. Gillani, Rehana Rahim, Khalid Saifullah
- **Copyright**: Copyright © 2021 Usman A. Gillani, Rehana Rahim, Khalid Saifullah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.02095 (`arXiv:2106.02095v1`); DOI: https://doi.org/10.1140/epjc/s10052-021-09641-4; arXiv gr-qc (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) above are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

* [`Papers/arxiv_2106_02095.lean`](Papers/arxiv_2106_02095/) — Root module re-exporting all
  eight formalization files below.
* [`Defs.lean`](Papers/arxiv_2106_02095/Defs.lean) — Auxiliary functions (`conformalFactor`,
  `rhoSq`, `polarMetricPoly`, `radialMetricPoly`, `deformFn`, `horizonFn`, `redshiftFn`),
  coordinate metric tensors for the Sec. 2.1 unnumbered charged accelerating non-Kerr metric
  (`metricMatrix`), uncharged Eq. (2.6) (`unchargedMetricMatrix`), charged accelerating Eq. (1.3)
  (`accChargedMatrix`), charged non-Kerr Eq. (1.1) (`chargedNonKerr23aMatrix`), Kerr--Newman, and
  Kerr; limiting reductions (`metricMatrix_charge_zero`, `metricMatrix_deform_zero`); smooth
  `(3, 1)` Lorentzian metric realization (`chargedAccNonKerrMetric`,
  `isLorentzianMetric_chargedAccNonKerr`, `isLorentzianMetric_unchargedAccNonKerr`); and standard
  black-hole non-vacuity witnesses on `exteriorDomain`.
* [`SpacetimeGeometry.lean`](Papers/arxiv_2106_02095/SpacetimeGeometry.lean) — Sec. 1 Kerr--Newman
  and Kerr reductions of Eqs. (1.1) and (1.3); metric determinant formula Eq. (2.3)
  (`metricMatrix_det`, `unchargedMetricMatrix_det`); determinant vanishing and positive-radius
  singularities on the intrinsic singularity locus `1 + h = 0`; explicit block-inverse
  `metricInvMatrix` and exact radial inverse `g^{rr}` (`metricMatrix_inv_rr`,
  `metricInvMatrix_rr_eq_zero_iff`); acceleration-horizon persistence/disappearance at
  `r_A = 1 / α` and `r_α = 1 / (α cos θ)`; infinite redshift surface `g_{tt} = 0` (Eqs. (2.4)--(2.5)
  and Sec. 2.2) and $\varepsilon$-independence; equatorial `(r, ε)` curve relations and triple
  intersections (`equatorial_triple_intersection_of_redshift_eq_zero`,
  `horizonFn_equatorial_pos_iff_eps_gt`); and charged/uncharged ergospheres with parameter
  witnesses.
* [`HorizonTopology.lean`](Papers/arxiv_2106_02095/HorizonTopology.lean) — 3D Cartesian coordinate
  horizon embedding `horizonSurface3D` in `EuclideanSpace ℝ (Fin 3)`, proving disconnected two-cap
  event horizons (`not_isPreconnected_*`, `not_isConnected_*`) and homeomorphisms to the unit sphere
  (`horizonSurface3DSphereHomeomorph`, `isConnected_*`, `isCompact_*`) for the exact charged
  (Fig. 1) and uncharged (Fig. 4) parameter tuples, plus general `horizonSurface3D` disconnection
  and negative-deformation spherical-horizon theorems.
* [`ErgosphereRedshiftRegimes.lean`](Papers/arxiv_2106_02095/ErgosphereRedshiftRegimes.lean) —
  Formal verification of charged Fig. 2 (`chgegro1`, `chgegro2`, `chergo3`) and uncharged Fig. 5
  (`nchgegro1`--`nchgegro3`) spherical-horizon ergospheres and outer infinite redshift surfaces
  enclosing disconnected two-lobe event horizons, together with Figs. 3 and 6 equatorial `(r, ε)`
  unique `r_∞`, triple-intersection, and turning-point horizon-absence theorems for
  `a ∈ {1/2, 3/4, 9/10}`, `α = 9/1000`, and `q ∈ [0, 1/100000]`.
* [`Thermodynamics.lean`](Papers/arxiv_2106_02095/Thermodynamics.lean) — Surface gravity $\kappa_+$
  derived as the horizon filter limit of the $t$-$r$ sector derivative (`trSectorW`,
  `trSectorPrefactor`, `tendsto_surfaceGravity_of_metricMatrix`, `surfaceGravity_eq`), Hawking
  temperature `hawkingTemp`, angular velocity `angularVelocity` (`-g_{tφ} / g_{φφ}`), horizon area
  `horizonArea` (`4πa / ω_+`), Bekenstein--Hawking entropy `bhEntropy`, electrostatic potential
  `electrostaticPotential`, and the substituted first law (`firstLaw_substitution_eq`,
  `firstLaw_substitution_charge_zero`), with regular `g_{φφ} ≠ 0` and `1 + h ≠ 0` guards.
* [`NonAccThermodynamics.lean`](Papers/arxiv_2106_02095/NonAccThermodynamics.lean) — `h = 0`
  horizon factorization (`horizonFn_deform_zero_eq`), uncharged singularity determinant vanishing,
  ring-singularity locus (`rhoSq_eq_zero_iff`), uncharged accelerating (`q = 0`, Sec. 3.2) and
  non-accelerating non-Kerr (`α = 0, q = 0`, Sec. 4) thermodynamic formulas, Hawking temperature
  positivity (`α = 0` and small `α`), negativity for `α ≥ 1 / r_+` (`1 - α² r_+² ≤ 0`), strict
  decrease with `α²`, baseline Table 2 `M = 30` temperature comparison
  (`exists_horizon_table2_temp_lt_nonAcc`), Second Law monotonicity in mass
  (`bhEntropy_kerrNewman_strictMono_mass`, `bhEntropy_nonAcc_strictMono_mass`,
  `exists_horizon_second_law_accel_table1`), and charge decreasing entropy
  (`bhEntropy_kerrNewman_strictAnti_charge`, `exists_horizon_charge_decreases_entropy_accel`).
* [`NumericalTables.lean`](Papers/arxiv_2106_02095/NumericalTables.lean) — Full rigorous
  Intermediate Value Theorem and interval verification of Table 1 (`table1_m50_crossover` at
  `2M = 1/α = 100` and `table1_second_law_chain` across `M ∈ {50, 55, 60, 65, 70}`, `q² ≤ 1/4`),
  Table 2 across all five rows `M ∈ {30, 35, 40, 45, 50}` and all three columns
  (`table2_nonAcc_rows`, `table2_accel_rows`), and strict interval witnesses separating exact
  evaluations from misprinted Table 2 cols. 1--3 entries (`table2_col3_discrepancy_witness`,
  `table2_cols1_2_discrepancy_witness`).
* [`Errata.lean`](Papers/arxiv_2106_02095/Errata.lean) — Formalized algebraic differences and
  concrete exterior/horizon counterexamples for typographical and algebraic discrepancies (§§1--7)
  in `arXiv:2106.02095v1`.

## Formalization Context

* **Axioms**: Every declaration in `Papers/arxiv_2106_02095/` compiles under standard Lean axioms
  only (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero open-conjecture
  axioms.
* **Paper scope**: Sections 1--5 of `ThermoAccNkerr_v10.tex` (`arXiv:2106.02095v1`) are formalized
  under the repaired metric and thermodynamic equations: metric tensors (Eqs. (1.1), (1.3), the
  Sec. 2.1 unnumbered metric, and Eq. (2.6)), limiting reductions, determinant Eq. (2.3), inverse
  radial component `g^{rr}`, acceleration horizons, redshift surface `g_{tt} = 0` (Eqs. (2.4)--(2.5)
  and Sec. 2.2), ergospheres, 3D horizon topology classifications (Figs. 1, 2, 4, 5), `(r, ε)`
  curve intersections and turning points (Figs. 3, 6), surface gravity, temperature, angular
  velocity, area, entropy, electrostatic potential, first-law substitutions, and temperature
  sign/comparison, Second Law, and charge-ordering theorems. The qualitative behavior of
  Figs. 7--12 and the numerical values of Tables 1--2 (`M = 50..70` and `M = 30..50`, `a = 1/2`,
  `α = 1/100`, `ε = 1/2`, `q² ≤ 1/4`) are proved via rigorous Intermediate Value Theorem
  existence/uniqueness bounds, monotonicity, and rational interval brackets rather than
  floating-point plotting. The prose remark stating that the Kretschmann scalar diverges on
  `1 + h = 0` (`ThermoAccNkerr_v10.tex:215--217`, given without an explicit formula in the source)
  is accompanied by formal proofs that `det(g) = 0` on `1 + h = 0` and `1 + h = 0` occurs at
  positive equatorial radius for `ε < 0`; cosmological-constant and future-work prose remarks
  (`ThermoAccNkerr_v10.tex:121, 596`) are non-theorem context.
* **Repaired discrepancies**: Source discrepancies (§§1--8: the `α = 0` $g_{\phi\phi}$ difference
  between the Sec. 2.1 unnumbered metric and Eq. (1.1), the horizon prefactor in Eqs. (2.1)--(2.2),
  the misplaced `\sin^2\theta` bracket in Eq. (3.3) `W(r, θ)`, the factored `P` in Eqs. (3.7),
  (3.9), (3.17), and (3.18), the omitted `P` in Eq. (3.13), the `-2αr_+`/`a²εM` first-law typos in
  Eqs. (3.14), (3.20), and Sec. 4, the `2π` vs. `4π` denominator and unparenthesized `A`/`S`
  numerators in Sec. 4 Eqs. (4.1)--(4.4), and numerical discrepancies across Table 2 cols. 1--3)
  are documented with formal counterexamples and interval separations in
  [Formalization Notes](#formalization-notes), [`Errata.lean`](Papers/arxiv_2106_02095/Errata.lean),
  and [`NumericalTables.lean`](Papers/arxiv_2106_02095/NumericalTables.lean).
