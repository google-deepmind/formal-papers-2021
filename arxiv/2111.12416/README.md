# Formalization of `arXiv:2111.12416v1`: Slow Passage Through a Hopf-Like Bifurcation in Piecewise Linear Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Slow passage through a Hopf-like bifurcation in piecewise linear systems: application to elliptic bursting*
- **Author(s)**: Jordi Penalva, Mathieu Desroches, Antonio E. Teruel, Catalina Vich
- **Copyright**: Copyright © 2021 Jordi Penalva, Mathieu Desroches, Antonio E. Teruel, Catalina Vich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.12416 (`arXiv:2111.12416v1`); DOI: https://doi.org/10.1063/5.0101778; arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a `sorry`-free Lean 4 formalization of the mathematical definitions,
lemmas, theorems, remarks, and explicit ODE solutions in `PDTV.tex`
(`arXiv:2111.12416v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero additional axioms.

All paper-specific definitions, lemmas, theorems, and remarks live in `namespace
Papers.arxiv_2111_12416` on canonical `EuclideanSpace ℝ (Fin 2)` / `EuclideanSpace ℝ (Fin 3)`
state spaces, `Flow.PeriodicTrajectory`, `Flow.ClosedOrbit`, and Lipschitz flows
(`TauCeti.flowOfLipschitz`), built on reusable piecewise-linear dynamical-systems modules in
`PaperLib.Dynamics.PiecewiseLinear`:

- `PaperLib.Dynamics.PiecewiseLinear.Basic`: continuous piecewise-linear maps (`twoZoneLinear`,
  `threeZoneLinear`), Lipschitz 3D vector fields, zone-wise ODE uniqueness, and affine drift /
  eigenvector invariance for canonical slow manifolds.
- `PaperLib.Dynamics.PiecewiseLinear.Lienard`: planar two-zone Liénard ODEs, global flows,
  explicit focus solutions, and quadratic energy estimates.
- `PaperLib.Dynamics.PiecewiseLinear.HopfLike`: half-return maps and stability/instability
  theorems for planar two-zone Liénard centers and foci.
- `PaperLib.Dynamics.PiecewiseLinear.BoundaryBifurcation`: planar piecewise-linear Hopf-like
  bifurcation and linear-amplitude limit-cycle families.
- `PaperLib.Dynamics.PiecewiseLinear.LimitCycleStability`: Poincaré return-map derivatives,
  Cauchy concavity ratio, opposite-side periodic non-existence, and primitive limit-cycle
  uniqueness.
- `PaperLib.Dynamics.PiecewiseLinear.OrbitalStability`: global Lipschitz bounds, `z₀ = 0`
  stability/repulsion dichotomy, equilibrium stability switch, and orbital stability/attraction vs.
  orbital instability for planar two-zone limit cycles.

### Scope Notes

- Every compiled mathematical definition, lemma, proposition, theorem, remark, and explicit
  zone solution in Sections 2–4 and Appendices A–B of `arXiv:2111.12416v1` is formalized under
  standard Lean axioms, with six source discrepancies documented and repaired (via verified
  counterexamples and sharp hypotheses) in [Formalization Notes](#formalization-notes).
- For Section 2, Theorem 1, `TwoRegionsDelay.lean` formalizes the unswitched
  right-zone delay bounds and `ε → 0^+` limit under `twoRegionSolR` (sharpening the `C(t), D(t)`
  modulation bounds), while `TwoRegionsSwitched.lean` proves that the true switched global flow
  `twoRegionFlow` leaves `{x ≥ 0}` before `d_R = 1` for small `ε > 0` and experiences cone
  trapping (`z_d^{\mathrm{sw}}(ε) ≥ z_{\min} > 0`) when `0 < k < m < 2`.
- For Appendix B (Algorithm 1) and Figure 2, `TwoRegionsWayInOut.lean`
  proves the exact distance discrepancy on the printed curve `twoRegionEntryCurve` (`δ + 2ε`) and
  constructs inhabited switched way-in/way-out orbits using `twoRegionEntryCurveCorrected`
  (`dist = δ`) across `{x ≤ 0}` and `{0 ≤ x}`.
- For Section 3.1 Lemma 6 and Theorem 3 (`BufferPointDelay.lean`, `BufferPointOrbit.lean`), the
  formalization verifies the lateral node-focus/saddle-focus regimes and nearby-orbit blocking for
  $0 < a < \frac{4}{\pi + 4}$, and proves three-real-root disproofs for
  $\frac{4}{\pi + 4} \le a < 1$.
- The paper's numerical ODE integrations, shooting-method plots (Figures 3–14), and numerical
  round-off table (Table 1) are outside theorem scope as floating-point programs; the exact
  algebraic and asymptotic formulas underlying them (including Table 1's `ϑ` bound noted in
  [Formalization Notes](#formalization-notes)) are formalized.

## Module Map

| Module | Paper Coverage (`PDTV.tex`, `arXiv:2111.12416v1`) | Key Declarations (`Papers.arxiv_2111_12416`) |
| :--- | :--- | :--- |
| [`TwoRegions.lean`](Papers/arxiv_2111_12416/TwoRegions.lean) | Section 2, Lemma 1, Appendix A (left/right zone solutions) | `twoRegionVec`, `twoRegionFlow`, `twoRegionFast_eq_stability_switch`, `twoRegionFast_supercritical_hopf_like`, `twoRegionFast_subcritical_hopf_like`, `twoRegionHopfConePos_invariant_and_foliated`, `twoRegionHopfConeNeg_invariant_and_foliated`, `twoRegionFastZeroSlice_no_periodic`, `twoRegionSolL`, `twoRegionSolR` |
| [`TwoRegionsDelay.lean`](Papers/arxiv_2111_12416/TwoRegionsDelay.lean) | Section 2 Lemma 2, unswitched Theorem 1 | `twoRegionDistR_eq`, `twoRegionModR_eq_cos`, `twoRegionModR_bounds`, `twoRegionModR_erratum_counterexample`, `twoRegionDistL_eq`, `twoRegionModL_bounds`, `twoRegionModL_erratum_counterexample`, `twoRegionMaxDelay_bounds`, `tendsto_twoRegionMaxDelay_nhdsGT_zero` |
| [`TwoRegionsSwitched.lean`](Papers/arxiv_2111_12416/TwoRegionsSwitched.lean) | Section 2 Theorem 1 on the true switched global flow `twoRegionFlow` | `twoRegionSwitchedDistR`, `twoRegionSwitchedDelayTime`, `twoRegionSwitchedDelay`, `twoRegionPointA_crosses_left_before_exit`, `twoRegionFlow_pointA_cone_trapping_of_lt` |
| [`TwoRegionsWayInOut.lean`](Papers/arxiv_2111_12416/TwoRegionsWayInOut.lean) | Section 2 Figure 2, Appendix B (Algorithm 1) | `twoRegionEntryCurve`, `twoRegionEntryCurveCorrected`, `twoRegionDistL_zero_entryCurve_gt`, `twoRegionWayInTime`, `twoRegionWayIn_crossing_eventually`, `twoRegionWayInWayOutExit`, `exists_twoRegionWayInWayOutExit`, `exists_twoRegionWayInWayOutOrbit` |
| [`ThreeRegions.lean`](Papers/arxiv_2111_12416/ThreeRegions.lean) | Section 3, Lemma 3, Remark 1, Appendix A (central zone solution) | `threeRegionVec`, `threeRegionFlow`, `threeRegionSolC`, `lemma_mk_connection`, `remark_centered_params`, `connSlopeMapDet`, `connSlopeMap_hasStrictFDerivAt_and_det` |
| [`ThreeRegionsHopf.lean`](Papers/arxiv_2111_12416/ThreeRegionsHopf.lean) | Section 3 Lemma 5, Eq. (21) | `threeRegionFastField`, `threeRegionFastFlow`, `threeRegionFastFlow_conj_left`, `threeRegionFastFlow_conj_right`, `lemma_hopf_like_bifurcation_left`, `lemma_hopf_like_bifurcation_right` |
| [`ThreeRegionsTransfer.lean`](Papers/arxiv_2111_12416/ThreeRegionsTransfer.lean) | Zone-shift conjugacies, central-strip transfer & right-zone confinement for Theorem 2 | `shiftL`, `shiftR`, `threeRegionFlow_shiftL`, `threeRegionFlow_shiftR`, `distL_entryCorrected_eq`, `threeRegionSlope_add_left_pos`, `central_strip_transfer_estimate`, `right_zone_exit_confinement` |
| [`ThreeRegionsDelay.lean`](Papers/arxiv_2111_12416/ThreeRegionsDelay.lean) | Section 3 Theorem 2 (Eq. (20)), Lemma 4 | `lemma_mu_rho_dichotomy`, `theorem_threeRegion_unbounded_delay`, `theorem_threeRegion_unbounded_delay_small_eps`, `threeRegionWayInTime`, `threeRegionCentralTime`, `threeRegionWayOutTime`, `theorem_threeRegion_wayIn_wayOut` |
| [`BufferPoint.lean`](Papers/arxiv_2111_12416/BufferPoint.lean) | Section 3.1, Eqs. (22)–(24), Appendix A (Eq. (38)) | `bufferField`, `bufferFlow`, `bufferCharPoly_vieta`, `saddleCenter_central_params`, `exists_left_complex_focus_spectral`, `exists_right_complex_focus_spectral`, `buffer_lateral_eigen_contradicts_lemma6`, `centralSol`, `hasDerivAt_centralSol`, `not_hasDerivAt_centralSolMisprint` |
| [`BufferPointDelay.lean`](Papers/arxiv_2111_12416/BufferPointDelay.lean) | Section 3.1 Lemma 6 | `rescaledConnMap`, `rescaledConnJacobianMat`, `rescaledConnJacobianMat_printed_erratum`, `exists_analytic_connection_params`, `bufferPoint_lemma6_real_roots_of_gt`, `exists_analytic_connection_strip` |
| [`BufferPointOrbit.lean`](Papers/arxiv_2111_12416/BufferPointOrbit.lean) | Section 3.1 Theorem 3 & nearby-orbit blocking | `bufferPoint_maximal_delay`, `exists_bufferPoint_maximal_delay_analytic`, `bufferFlow_left_reach_switchingPoint`, `bufferPoint_nearby_orbit_blocking`, `exists_bufferPoint_nearby_orbit_blocking_analytic`, `bufferPoint_analytic_witness_one_third` |
| [`DoiKumagai.lean`](Papers/arxiv_2111_12416/DoiKumagai.lean) | Section 4, Lemma 7 | `dkVec`, `dkFlow`, `dk_canonical_bursting_spectral`, `dk_canonical_bursting_equilibria`, `dkSlowSegmentLeft`, `dkSlowSegmentMid`, `lemma_dk_connection`, `dkSlowSegment_inter_nonempty_iff`, `dk_boundary_eq_iff`, `exists_dk_connection_slow_branches` |
| [`DoiKumagaiModified.lean`](Papers/arxiv_2111_12416/DoiKumagaiModified.lean) | Section 4 modified 4-zone DK model & stiffness analysis | `dkModNullcline`, `dkModVec`, `dkModFlow`, `dk_mid_eigenvalues_isBigO`, `dk_mid_eigenvalues_isBigO_const`, `dk_stiffness_coeff_discrepancy`, `dk_mod_nonstiff_same_order`, `exists_dk_mid_eigenvalue_branch` |
| [`../arxiv_2111_12416.lean`](Papers/arxiv_2111_12416/) | Top-level umbrella import | Publicly re-exports all thirteen paper modules above |
| [Formalization Notes](#formalization-notes) | Compiled preprint discrepancies & repairs | Verified counterexamples and sharp repairs covering Sections 2–4 and Appendices A–B |

## Formalization Notes

Six compiled source discrepancies in `arXiv:2111.12416v1` (`PDTV.tex`) are logged and repaired in
[Formalization Notes](#formalization-notes):

1. **Lemma 2, Theorem 1 & Table 1 (lines 244, 250, 262, 270, 274, 323–340, 583)**: exact
   modulations $C(t) = 1 + \frac{k}{2}\cos(\dots)$ and $D(t) = 1 - \frac{m}{2}\cos(\dots)$ fall
   below $1/16$ for $k, m \in [15/8, 2)$ (`twoRegionModR_erratum_counterexample`,
   `twoRegionModL_erratum_counterexample`), and on the true switched flow `twoRegionFlow` orbits
   from $\mathbf{p}^a$ leave $\{x \ge 0\}$ before $d_R = 1$ with cone trapping when $0 < k < m < 2$
   (`twoRegionPointA_crosses_left_before_exit`, `twoRegionFlow_pointA_cone_trapping_of_lt`).
2. **Figure 2 / Appendix B, Remark 1, Theorem 2 & Lemma 5 proof (lines 317, 437–439, 465, 542–544, 1021)**:
   the printed entry segment $\mathcal{R}$ uses $+\varepsilon$ instead of $-\varepsilon$ (giving
   distance $\delta + 2\varepsilon$, `twoRegionDistL_zero_entryCurve_gt`), Remark 1 drops
   $(\mu - \rho)/(\varepsilon\mu^2\sqrt{A})$, Theorem 2's summary formula uses unsigned $z_{\mathrm{in}} = -z_i$
   with bounded $O(1)$ modulation oscillation, and Lemma 5's proof prose swaps `"supercritical"` and
   `"subcritical"` relative to lines 516–517.
3. **Lemma 6 lateral spectral swap & $a < 4/(\pi + 4)$ threshold (lines 640, 675)**: line 640 swaps
   saddle-focus and node-focus assignments between left and right zones (`buffer_lateral_eigen_contradicts_lemma6`),
   and complex-conjugate lateral spectra require $0 < a < \frac{4}{\pi + 4}$, whereas
   $\frac{4}{\pi + 4} \le a < 1$ yields three real lateral roots (`bufferPoint_lemma6_real_roots_of_gt`).
4. **Appendix A Eq. (38) (line 999)**: the third entry of $\mathbf{a}_0$ is $\varepsilon a$
   rather than $\varepsilon$ (`not_hasDerivAt_centralSolMisprint`, `hasDerivAt_centralSol`).
5. **Lemma 6 Jacobian matrix (lines 705–712)**: entries $(1, 2)$ and $(2, 3)$ carry sign slips,
   making the true determinant $a^3\pi$ rather than $-a^2\pi(a - 1)$ (`rescaledConnJacobianMat_printed_erratum`).
6. **Section 4 Lemma 7 & DK stiffness (lines 795, 882–885)**: Lemma 7 requires the closed segment
   $x_M(\tau_M) \in [-1, 1]$ at the boundary equilibrium $\mathbf{e} = (-1, -1/a, -1/b)$
   (`dkSlowSegmentMid`, `lemma_dk_connection`), and expanding $p_M(\lambda)$ yields denominator
   $1 - a$ rather than $a + 1$ under the negative complex-focus discriminant $(1 - \eta_0 a)^2 < 4\eta_0(1 - a)$
   (`dk_stiffness_coeff_discrepancy`, `dk_mid_eigenvalues_isBigO_const`).

This document records mathematical discrepancies identified in the compiled LaTeX source
`PDTV.tex` (`arXiv:2111.12416v1`) of Jordi Penalva, Mathieu
Desroches, Antonio E. Teruel, and Catalina Vich, *Slow passage through a Hopf-like bifurcation
in piecewise linear systems: application to elliptic bursting* (DOI: `10.1063/5.0101778`),
together with verified Lean 4 counterexamples and sharp repaired statements in
`Papers/arxiv_2111_12416/`.

### 1. Section 2, Lemma 2 (Lines 244, 250, 262, 270, 274), Theorem 1 (Lines 323–340), and Table 1 (Line 583): Modulation Bounds and Switched-Flow Obstruction

- **Compiled statements (`arXiv:2111.12416v1`, `PDTV.tex`, lines 244, 250, 262, 270, 274, 323–340, 583)**:
  1. In the proof of Lemma 2 (lines 262, 270, 274), the squared horizontal
     distance is
     $$d_r^2(t) = \vartheta^2 \mathrm{e}^{kt} C(t), \qquad \vartheta^2 = \frac{4}{4 - k^2}\bigl((y_0 + \varepsilon)^2 + (z_0 + k\varepsilon)(z_0 - ky_0)\bigr),$$
     with $C(t) = \cos^2(\theta_1 + \xi_k t) + \cos^2(\theta_2 + \xi_k t)$, which line 274 writes as
     $$C(t) = 1 + \frac{1}{2}\sqrt{\frac{k^2 + 3}{2}}\sin\left(\sqrt{4 - k^2}\,t + \frac{\pi}{2} + \varphi\right).$$
     From this, lines 244 and 250 assert the uniform bounds $\frac{1}{16} < |C(t)| < 2$ and
     $\frac{1}{16} < |D(t)| < 2$ for all $0 < k < 2$ and $0 < m < 2$ (and line 583 uses
     $C(t) > 1/16$ to write $\sqrt{1 / (2\mathrm{e}^{kt})} < \vartheta < \sqrt{16 / \mathrm{e}^{kt}}$
     for Table 1). Theorem 1 (Eq. (12), line 328) similarly states the upper bound
     $$z_d < -\frac{2\varepsilon}{k}\ln\left(\frac{m + k}{2\sqrt{4 - k^2}}\varepsilon\right) + m\varepsilon.$$
  2. In the proof of Theorem 1 (lines 333–340), the unswitched right-zone formula Eq. (9)
     is applied all the way from $\mathbf{p}^a = (0, -\varepsilon, m\varepsilon)$ to exit at
     $d_R(t_d, \mathbf{p}^a) = 1$ without verifying half-space confinement $x(t) > 0$.
- **Mathematical discrepancies**:
  1. Using $\cos(\theta_1 - \theta_2) = k/2$ and $\cos(\theta_{L,1} - \theta_{L,2}) = -m/2$, the
     exact trigonometric identities are
     $$C(t) = 1 + \frac{k}{2}\cos\left(\sqrt{4 - k^2}\,t + \theta_1 + \theta_2\right), \qquad D(t) = 1 - \frac{m}{2}\cos\left(\sqrt{4 - m^2}\,t + \theta_{L,1} + \theta_{L,2}\right)$$
     (`twoRegionModR_eq_cos` and `twoRegionModL_eq_cos` in `TwoRegionsDelay.lean`). Their sharp
     ranges over $t \in \mathbb{R}$ are $[1 - k/2, 1 + k/2] \subset (0, 2)$ and
     $[1 - m/2, 1 + m/2] \subset (0, 2)$ (`twoRegionModR_bounds`, `twoRegionModL_bounds`). For
     all $k \in [15/8, 2)$ or $m \in [15/8, 2)$, the minimum values $1 - k/2 \le 1/16$ and
     $1 - m/2 \le 1/16$ violate the strict $> 1/16$ bound (affecting line 244, line 250, the
     printed upper bound in line 328, and the upper $\vartheta$ bound in line 583 / Table 1).
  2. Along the actual two-zone switched flow `twoRegionFlow m k ε` starting at $\mathbf{p}^a$, the
     unswitched trajectory `twoRegionSolR` crosses into $\{x < 0\}$ before $d_R = 1$ for
     sufficiently small $\varepsilon > 0$, so `twoRegionFlow` switches back into $\{x < 0\}$ while
     $d_R^{\mathrm{sw}} < 1$. Moreover, when $0 < k < m < 2$, the attracting fast-subsystem cone
     traps the switched trajectory near $\mathcal{S}_\varepsilon^r$ at distance $O(\varepsilon + \varepsilon t)$,
     preventing $z_d^{\mathrm{sw}}(\varepsilon) \to 0$.
- **Counterexamples & sharp repairs**:
  - `Papers.arxiv_2111_12416.twoRegionModR_erratum_counterexample` (`TwoRegionsDelay.lean`):
    exhibits $k = 31/16 \in (0, 2)$, $\varepsilon = 1$, $(y_0, z_0) = (-1, 0) \neq \mathbf{p}^r$,
    and $t > 0$ (remaining in $\{x > 0\}$ on $(0, t]$) with $C(t) = 1/32 < 1/16$.
  - `Papers.arxiv_2111_12416.twoRegionModL_erratum_counterexample` (`TwoRegionsDelay.lean`):
    exhibits $m = 31/16 \in (0, 2)$, $\varepsilon = 1$, $(y_0, z_0) = (-1, 0) \neq \mathbf{p}^a$,
    and $t < 0$ (remaining in $\{x < 0\}$ on $[t, 0)$) with $D(t) = 1/32 < 1/16$.
  - `Papers.arxiv_2111_12416.twoRegionMaxDelay_bounds` (`TwoRegionsDelay.lean`): proves for the
    unswitched right-zone solution (`twoRegionSolR`) the sharp universal bounds
    $$-\frac{2\varepsilon}{k}\ln\left(\frac{2\sqrt{2}(m + k)}{\sqrt{4 - k^2}}\varepsilon\right) + m\varepsilon < z_d \le -\frac{2\varepsilon}{k}\ln\left(\frac{\sqrt{2}(m + k)}{\sqrt{2 + k}}\varepsilon\right) + m\varepsilon$$
    for all $0 < m$, $0 < k < 2$, and $\varepsilon > 0$, recovers line 328's strict upper bound for
    $0 < k < 15/8$, and proves $z_d(\varepsilon) \to 0$ as $\varepsilon \to 0^+$
    (`tendsto_twoRegionMaxDelay_nhdsGT_zero`).
  - `Papers.arxiv_2111_12416.twoRegionPointA_crosses_left_before_exit` (`TwoRegionsSwitched.lean`):
    constructs an explicit counterexample at $(m, k, \varepsilon) = (1, 1, 1/1000)$ (where
    $\varepsilon < \sqrt{4 - k^2}/(2\sqrt{2}(m + k))$) and proves generally for all $m > 0$,
    $0 < k < 2$, and small $\varepsilon > 0$ that `twoRegionSolR` crosses into $\{x < 0\}$
    before $d_R = 1$, forcing `twoRegionFlow` into $\{x < 0\}$ while $d_R^{\mathrm{sw}} < 1$.
  - `Papers.arxiv_2111_12416.twoRegionFlow_pointA_cone_trapping_of_lt` (`TwoRegionsSwitched.lean`):
    proves for $0 < k < m < 2$ that $d_R^{\mathrm{sw}}(t, \mathbf{p}^a) \le C_d(\varepsilon + \varepsilon t)$
    for all $\varepsilon, t \ge 0$ and that any unit exit forces $z_d^{\mathrm{sw}}(\varepsilon) \ge z_{\min} > 0$
    uniformly for small $\varepsilon > 0$, refuting $z_d^{\mathrm{sw}}(\varepsilon) \to 0$ on the
    switched flow.

### 2. Section 2 Figure 2 & Appendix B (`PDTV.tex:317, 1021`), Section 3 Remark 1 (`PDTV.tex:437–439`), Theorem 2 (`PDTV.tex:465`), and Lemma 5 Proof (`PDTV.tex:542–544`)

- **Figure 2 caption (`PDTV.tex:317`) and Appendix B Algorithm 1 line 4 (`PDTV.tex:1021`)**:
  - The entry curve is printed as $\mathcal{R} = \{(z - m\varepsilon,\, \varepsilon - m(z - m\varepsilon) + \delta,\, z)\}$
    ($\delta = 1$ in Figure 2) while claiming horizontal distance $\delta$ from
    $\mathcal{S}_\varepsilon^a = \{(x, -mx - \varepsilon, x + m\varepsilon)\}$. Because the $y$-offset
    should be $-\varepsilon$ rather than $+\varepsilon$, `twoRegionDistL_zero_entryCurve_gt`
    (`TwoRegionsWayInOut.lean`) proves that for every $\varepsilon > 0$ and $\delta > 0$, the
    printed segment `twoRegionEntryCurve` has slice distance $\delta + 2\varepsilon > \delta$. The
    corrected segment `twoRegionEntryCurveCorrected` attains distance $|\delta|$
    (`dist_twoRegionEntryCurveCorrected_slicePointL`) and realizes true switched way-in/way-out
    orbits (`exists_twoRegionWayInWayOutOrbit`).
- **Section 3 Remark 1 (`PDTV.tex:437–439`)**:
  - The Jacobian expression printed at lines 437–439 omits the positive scaling prefactor
    $\frac{\mu - \rho}{\varepsilon\mu^2\sqrt{A}}$ relative to the true determinant
    `connSlopeMapDet` of $(\rho, \mu) \mapsto (m(\rho, \mu), k(\rho, \mu))$
    (`connSlopeMap_hasStrictFDerivAt_and_det` in `ThreeRegions.lean`). Since
    $\frac{\mu - \rho}{\varepsilon\mu^2\sqrt{A}} > 0$ for $\rho < 0 < \mu$ and $\varepsilon > 0$,
    the nonvanishing criterion $(\mu - \rho)\sqrt{A} > \varepsilon A$ remains unchanged.
- **Section 3 Theorem 2 (`PDTV.tex:465, 478–481`)**:
  - The summary formula $z_{\mathrm{out}} = \frac{m}{k} z_{\mathrm{in}} - \frac{2\varepsilon}{k}\ln\left|\frac{\rho}{\mu}\right|$
    uses the unsigned entry height $z_{\mathrm{in}} = |z_i| = -z_i$ ($z_i < 0$), and omitting the
    bounded oscillatory ratios $D(0)/D(s_L)$ and $C(t_o)/C(0)$ from Lemma 2 leaves a bounded
    $O(1)$ remainder around $(m/k)(-z_i) - (2\varepsilon/k)\ln|\rho/\mu|$; subtracting those
    modulation log terms gives convergence to $0$ (`theorem_threeRegion_wayIn_wayOut` in
    `ThreeRegionsDelay.lean`).
- **Section 3 Lemma 5 proof (`PDTV.tex:542–544`)**:
  - The statement of Lemma 5 (lines 516–517) correctly identifies $l - m > 0$ (resp. $l + k > 0$)
    as **subcritical** and $l - m < 0$ (resp. $l + k < 0$) as **supercritical**, matching the
    bifurcation sides and stability conclusions. However, lines 542 and 544 in the proof prose
    reverse `"supercritical"` and `"subcritical"` while describing the same unstable/stable cycle
    regimes. `lemma_hopf_like_bifurcation_left` and `lemma_hopf_like_bifurcation_right`
    (`ThreeRegionsHopf.lean`) formalize the bifurcation matching lines 516–517 and standard
    criticality terminology.

### 3. Section 3.1, Lemma 6 (Lines 640, 675): Lateral Spectral Swap and $a < \frac{4}{\pi + 4}$ Complex-Focus Threshold

- **Compiled statements (`arXiv:2111.12416v1`, `PDTV.tex`, lines 640, 675)**:
  - Line 640 asserts that the left half-space is of **saddle-focus** type ($\lambda_L\alpha_L < 0$)
    and the right half-space is of **node-focus** type ($\lambda_R\alpha_R > 0$), contradicting
    line 675 ($\alpha_L < 0, \lambda_L < 0$ and $\alpha_R > 0, \lambda_R < 0$) and line 761.
  - Line 640 also states existence of positive connection branches $m(a,\varepsilon), k(a,\varepsilon) = \frac{a\pi}{2(1 - a)} + O(\varepsilon)$
    under the assumption of complex-conjugate lateral eigenvalues without stating the upper threshold
    $a < \frac{4}{\pi + 4}$.
- **Counterexamples & sharp repairs**:
  - `Papers.arxiv_2111_12416.buffer_lateral_eigen_contradicts_lemma6` (`BufferPoint.lean`):
    proves for all $m > 0$, $k > 0$, and $0 < \varepsilon < m$ that any complex-conjugate spectral
    factorizations satisfy $-m < \lambda_L < 0$, $\lambda_R < 0$, $0 < \lambda_L\alpha_L$ (left
    **node-focus**), and $\lambda_R\alpha_R < 0$ (right **saddle-focus**), disproving line 640;
    `exists_left_complex_focus_spectral` and `exists_right_complex_focus_spectral` construct these
    complex-focus factorizations for $0 < m, k < 2$ and small $\varepsilon > 0$.
  - `Papers.arxiv_2111_12416.bufferPoint_lemma6_real_roots_of_gt` (`BufferPointDelay.lean`):
    proves that for all $\frac{4}{\pi + 4} \le a < 1$ (so $m_0 = \frac{a\pi}{2(1 - a)} \ge 2$),
    the $\varepsilon = 0$ lateral characteristic polynomials factor completely over $\mathbb{R}$
    with no complex-conjugate roots, and at $a = \frac{4}{5} \in (\frac{4}{\pi + 4}, 1)$
    ($m_0 = 2\pi > 2$) the lateral characteristic polynomials along the analytic connection curves
    have three distinct real roots for all small $\varepsilon > 0$. While the real-analytic IFT
    connection (`exists_analytic_connection_params`, `exists_analytic_connection_strip`) holds for
    $0 < a < 1$, the lateral complex-focus hypotheses of Lemma 6 and Theorem 3 require
    $0 < a < \frac{4}{\pi + 4}$ (`exists_bufferPoint_maximal_delay_analytic`,
    `exists_bufferPoint_nearby_orbit_blocking_analytic` in `BufferPointOrbit.lean`).

### 4. Appendix A, Eq. (38) (Line 999): Missing Factor of $a$ in $\mathbf{a}_0$

- **Compiled statement (`arXiv:2111.12416v1`, `PDTV.tex`, line 999)**:
  In Appendix A (Eq. (38)), the constant forcing vector in the central-zone solution
  $\mathbf{u}_C(t; 0, \mathbf{p}) = P \mathrm{e}^{Jt} P^{-1}(\mathbf{p} + A^{-1}\mathbf{a}_0) - A^{-1}\mathbf{a}_0$
  is printed as $\mathbf{a}_0 = (n, 0, \varepsilon)^T$.
- **Mathematical discrepancy**:
  In Eq. (23) (line 625), the third differential equation is
  $\dot{z} = \varepsilon(a - x) = -\varepsilon x + \varepsilon a$, so $\mathbf{a}_0 = (n, 0, \varepsilon a)^T$.
- **Counterexample & sharp repair**:
  - `Papers.arxiv_2111_12416.not_hasDerivAt_centralSolMisprint` (`BufferPoint.lean`): proves
    that for every $\varepsilon \neq 0$ and $a \neq 1$, `centralSolMisprint` formed with
    $\mathbf{a}_0 = (n, 0, \varepsilon)^T$ fails to solve Eq. (23) at
    $t = 0$ (third derivative entry equals $\varepsilon$ rather than $\varepsilon a$).
  - `Papers.arxiv_2111_12416.hasDerivAt_centralSol` (`BufferPoint.lean`): proves that
    `centralSol` formed with $\mathbf{a}_0 = (n, 0, \varepsilon a)^T$ solves
    Eq. (23) for all $t, \varepsilon \in \mathbb{R}$.

### 5. Section 3.1, Lemma 6 (Lines 705–712): Sign Slips in the Connection Jacobian Matrix and Determinant

- **Compiled statement (`arXiv:2111.12416v1`, `PDTV.tex`, lines 705–712)**:
  Evaluating the Jacobian $D_{m,k,\tau}(\mathbf{s})$ of Eq. (28) at
  $\mathbf{s} = (a, \frac{a\pi}{2(1 - a)}, \frac{a\pi}{2(1 - a)}, \pi, 0)$ prints
  $$D_{m,k,\tau}(\mathbf{s}) = \begin{pmatrix} 2a - 1 & 1 & a \\ 0 & 0 & a\frac{a\pi}{2(a - 1)} \\ a - 1 & a - 1 & a \end{pmatrix}, \qquad \det\bigl(D_{m,k,\tau}(\mathbf{s})\bigr) = -a^2\pi(a - 1).$$
- **Mathematical discrepancy**:
  Differentiating the $\varepsilon = 0$ limits $a\tau + am(1 - \cos\tau) - (m + k)$ with respect to
  $k$ yields $-1$ rather than $+1$, and differentiating $-am\sin\tau$ with respect to $\tau$ at
  $(m_0, \pi)$ yields $-am_0\cos\pi = am_0 = \frac{a^2\pi}{2(1 - a)} = -a\frac{a\pi}{2(a - 1)}$.
  The exact Jacobian and determinant are
  $$\begin{pmatrix} 2a - 1 & -1 & a \\ 0 & 0 & \frac{a^2\pi}{2(1 - a)} \\ a - 1 & a - 1 & a \end{pmatrix}, \qquad \det = a^3\pi,$$
  both nonzero whenever $a \notin \{0, 1\}$, preserving the Implicit Function Theorem step.
- **Counterexample & sharp repair**:
  - `Papers.arxiv_2111_12416.rescaledConnJacobianMat_printed_erratum` (`BufferPointDelay.lean`):
    proves for every $a \notin \{0, 1\}$ that `rescaledConnJacobianMat a` differs from
    `rescaledConnJacobianMatPrinted a` in entries $(1, 2)$ and $(2, 3)$, and verifies
    $a^3\pi \neq -a^2\pi(a - 1)$ at the standing parameter $a = 1/3 \in (0, 1)$ ($\pi/27 \neq 2\pi/27$).
  - `Papers.arxiv_2111_12416.exists_analytic_connection_params` uses `rescaledConnJacobianMat a`
    and `rescaledConnJacobianDet a = a^3\pi`.

### 6. Section 4, Lemma 7 (Line 795) and Modified Doi–Kumagai Stiffness (Lines 882–885): Boundary Closure and $a + 1$ vs. $1 - a$ Denominator

- **Lemma 7 open vs. closed middle slow-manifold segment (`PDTV.tex:795`)**:
  - Line 795 restricts the middle slow-manifold segment to the open inequality $|x_M(\tau)| < 1$,
    whereas Lemma 7 states that the left and middle slow manifolds connect if and only if the
    equilibrium lies on the switching boundary $\{x = -1\}$ ($x_{0,L} = x_{0,M} = -1$, i.e.,
    $\mathbf{e} = (-1, -1/a, -1/b)$). At $x_{0,M} = -1$, $|x_M(0)| = |-1| = 1$ lies on the
    closure boundary rather than in $(-1, 1)$. Using the closed middle segment
    $x_M(\tau_M) \in [-1, 1]$ (`dkSlowSegmentMid` in `DoiKumagai.lean`), `lemma_dk_connection`,
    `dkSlowSegment_inter_nonempty_iff`, `dk_boundary_eq_iff`, and
    `exists_dk_connection_slow_branches` establish the equivalence along proved real slow
    eigenvalue branches $\lambda_L(\varepsilon), \lambda_M(\varepsilon) \to 0$.
- **Modified DK stiffness denominator $a + 1$ vs. $1 - a$ (`PDTV.tex:882–885`)**:
  - For strip $M = \{\mu < x < 1\}$, lines 882–885 print
    $$\lambda_M = \frac{1}{a + 1}(ab - a - b)\varepsilon + O(\varepsilon^2), \qquad \alpha_M = \frac{1 - a\eta}{2} + \frac{a}{2(a + 1)}(1 - 2b)\varepsilon + O(\varepsilon^2).$$
    Expanding the paper's own characteristic polynomial $p_M(\lambda)$ (line 824) at
    $\varepsilon = 0$ yields $p_M(\lambda)|_{\varepsilon=0} = -\lambda^3 + (1 - \eta a)\lambda^2 - \eta(1 - a)\lambda$,
    whose $\lambda^1$ coefficient is $-\eta(1 - a)$ rather than $-\eta(a + 1)$.
  - Furthermore, identifying $\alpha_M = (1 - \varepsilon b - \eta a - \lambda_M)/2$ as the real
    part of a complex-conjugate eigenvalue pair (`PDTV.tex:871, 884`) requires the negative
    discriminant $(1 - \eta_0 a)^2 < 4\eta_0(1 - a)$ (and $0 < a < 1$ under the modified DK non-stiffness condition).
- **Counterexample & sharp repair**:
  - `Papers.arxiv_2111_12416.dk_stiffness_coeff_discrepancy` (`DoiKumagaiModified.lean`):
    verifies at the canonical parameters $a = 4/5$, $b = 1/2$, $\eta = 1/2$ that the true
    $O(\varepsilon)$ coefficients are $(ab - a - b)/(1 - a) = -9/2 \neq -1/2$ and
    $a/(2(1 - a)) = 2 \neq 0$.
  - `Papers.arxiv_2111_12416.dk_mid_eigenvalues_isBigO` and
    `Papers.arxiv_2111_12416.dk_mid_eigenvalues_isBigO_const` (`DoiKumagaiModified.lean`):
    prove the exact expansions
    $$\lambda_M(\varepsilon) = \frac{ab - a - b}{1 - a}\,\varepsilon + O(\varepsilon^2), \qquad \alpha_M(\varepsilon) = \frac{1 - a\eta}{2} + \frac{a}{2(1 - a)}\,\varepsilon + O(\varepsilon^2)$$
    together with a complex-conjugate pair ($\beta_M(\varepsilon) > 0$) near $\varepsilon = 0$
    under $\eta_0 \neq 0$, $1 - a \neq 0$, and $(1 - \eta_0 a)^2 < 4\eta_0(1 - a)$;
    `dk_mod_nonstiff_same_order` proves that under the modified DK non-stiffness condition with $0 < a < 1$,
    both $\lambda_M(\varepsilon)$ and $\alpha_M(\varepsilon)$ are $O(\varepsilon)$ with
    $\beta_M(\varepsilon) > 0$.
