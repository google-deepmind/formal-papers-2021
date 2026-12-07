# Formalization of *Optimizing RRH Placement Under a Noise-Limited Point-to-Point Wireless Backhaul*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical system model, backhaul outage probability derivation, and Lagrangian placement optimization equations from Hussein A. Ammar, Raviraj Adve, Shahram Shahbazpanahi, and Gary Boudreau, *Optimizing RRH Placement Under a Noise-Limited Point-to-Point Wireless Backhaul* (`arXiv:2102.02970v2`).

## Source & Attribution

- **Title**: *Optimizing RRH Placement Under a Noise-Limited Point-to-Point Wireless Backhaul*
- **Author(s)**: Hussein A. Ammar, Raviraj Adve, Shahram Shahbazpanahi, Gary Boudreau
- **Copyright**: Copyright © 2021 Hussein A. Ammar, Raviraj Adve, Shahram Shahbazpanahi, Gary Boudreau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.02970 (`arXiv:2102.02970v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2102_02970/` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with supporting special-function theory for the first-order Marcum $Q$-function $Q_1(a, b)$ in `PaperLib/Analysis/SpecialFunctions/MarcumQ.lean`.

### Module Overview

- [`Papers/arxiv_2102_02970/Defs.lean`](Papers/arxiv_2102_02970/Defs.lean):
  - Planar coordinates on `EuclideanSpace ℝ (Fin 2)` (`PlanePoint`, `mkPlanePoint`), multi-cell network parameters (`NetworkParams`), CU/RRH spatial deployments (`NetworkDeployment`, `NetworkDeployment.updateRRH`), access/backhaul Euclidean distances, large-scale path-loss law $\ell(d) = (1 + d / d_0)^{-\alpha}$, and hotspot traffic configuration (`HotspotConfig`).
- [`Papers/arxiv_2102_02970/SystemModel.lean`](Papers/arxiv_2102_02970/SystemModel.lean):
  - Path-loss monotonicity and distance/Cartesian partial derivatives (`Section II`).
  - Downlink access received signal decomposition (`eq. 1`), zero-forcing beamforming (ZF-BF) precoder $\mathbf{W}_q = \mathbf{H}_q (\mathbf{H}_q^H \mathbf{H}_q)^{-1} \bm{\mu}_q$ (`eq. 2`), average power normalization coefficient $\mu_{qk}$ (`eq. 3`), algebraic proof of intra-cluster interference cancellation (`zfPrecoder_conjTranspose_mul`, `zfPrecoder_intraCluster_cancellation`, `intraClusterInterference_zfPrecoder_eq_zero`, `receivedAccessSignal_zfPrecoder_eq`), and diagonal large-scale fading matrix $\mathbf{D}_{q, u_k}$ with trace identity $\mathrm{tr}\{\mathbf{D}_{q, u_k}\} = \xi(q, u_k)$.
  - Mixture hotspot traffic probability density (`Section III.A`, `eq. 5`), empirical and traffic-averaged inter-cell interference (`eqs. 9–10`), effective inverse SINR factor $\gamma_k(\mathbf{x}_{-q}, \mathbf{y}_{-q})$ (`eq. 8`), user access spectral efficiency lower bound (`eq. 7`), and cell-averaged access spectral efficiency (`eq. 12`).
- [`Papers/arxiv_2102_02970/BackhaulOutage.lean`](Papers/arxiv_2102_02970/BackhaulOutage.lean):
  - Rician fading power density $f(\delta)$ (`Appendix A`, line 701), exact scaling identity relating $f(\delta)$ to the noncentral $\chi^2_2$ probability density, upper-tail vanishing of $Q_1(a, b)$, and induced probability measure `ricianPowerMeasure` (`isProbabilityMeasure_ricianPowerMeasure`).
  - Instantaneous (`backhaulInstRate`) and ergodic (`backhaulAvgRate`, `eq. 4`) backhaul spectral efficiency, and equivalence of the backhaul rate outage event $\omega_c R_{qn}^{(b)} \le K\omega \bar{R}_q$ with the fading power threshold $\delta \le \zeta_{qn}(\mathbf{x}, \mathbf{y})$ (`eq. 28`, `backhaulInstRate_le_iff`).
  - Closed-form backhaul outage probability $P_{qn}(\mathbf{x}, \mathbf{y}) = 1 - Q_1(\frac{\sqrt{2}\eta_1}{\eta_2}, \frac{\sqrt{2\zeta_{qn}}}{\eta_2})$ (`Section III.C` Proposition, `eqs. 13–14`), its integral derivation (`Appendix A`, `eq. 29`), its measure-theoretic probability realization (`backhaulOutageProb_eq_measure`), and its Rayleigh fading specialization at $\eta_1 = 0$ (`backhaulOutageProb_rayleigh`).
- [`Papers/arxiv_2102_02970/PlacementOptimization.lean`](Papers/arxiv_2102_02970/PlacementOptimization.lean):
  - Auxiliary Marcum-$Q$ argument factorization $J_{1_{qn}} = J_{2_{qn}} J_{3_q}$ (`eq. 15`), direct Lagrangian formulation (`Section IV.A`, `eq. 16`), multiplier gradient and projected ascent update (`eqs. 23–24`), confluent hypergeometric identity $\mathrm{Re}\,{}_0\tilde{F}_1(; 1; z) = I_0(2\sqrt{z})$ (line 439), spatial partial derivatives of access spectral efficiency (`userAccessRate_hasDerivAt_x`, `userAccessRate_hasDerivAt_y`), gradient coefficients $A_1, A_2, A_3, A_4$ (`eqs. 19–22`), and algebraic fixed-point stationarity equivalences (`eqs. 17–18`).
  - Distance-based backhaul constraint equivalence $P_{qn} \le \epsilon \iff \bar{d}_{qn} / \bar{d}_{\mathrm{out}} \le 1$ (`Section IV.B`, `eq. 25b`, `backhaulOutageProb_le_iff_dist_le`), distance-constrained Lagrangian `distLagrangian`, and algebraic stationarity equivalences (`eqs. 26–27`).
  - Concrete non-degenerate 2-cell network witness (`sampleNetworkParams`, `sampleNetworkDeployment`, `sampleNetwork_joint_nonvacuity`).
- [`Papers/arxiv_2102_02970/AccessDerivatives.lean`](Papers/arxiv_2102_02970/AccessDerivatives.lean):
  - Coordinate derivatives of backhaul distance (`backhaulDist_hasDerivAt_x`, `backhaulDist_hasDerivAt_y`), uniform spatial gradient and rate bounds (`abs_a1Weight_mul_sub_x_le`, `abs_a1Weight_mul_sub_y_le`, `userAccessRate_le_bound`), continuity of `iciTerm`, `gammaFactor`, and `userAccessRate`, and Lebesgue-measure Leibniz differentiation under the integral sign for `cellAvgAccessRate` (`cellAvgAccessRate_hasDerivAt_x_volume`, `cellAvgAccessRate_hasDerivAt_y_volume`), plus the concrete hotspot witness `sampleCell_accessRate_pos_and_hasDerivAt`.
- [`Papers/arxiv_2102_02970/LagrangianDerivatives.lean`](Papers/arxiv_2102_02970/LagrangianDerivatives.lean):
  - Full chain-rule partial derivatives of $J_{2_{qm}}$, $J_{3_q}$, $J_{1_{qn}}$, $P_{qn}$, and `directLagrangian` with respect to $(x_{qm}, y_{qm})$, and end-to-end Lebesgue-integral stationarity equivalences (`directLagrangian_cellAvgAccessRate_stationary_x_iff`, `directLagrangian_cellAvgAccessRate_stationary_y_iff`, `eqs. 17–18`).
- [`Papers/arxiv_2102_02970/DistanceOptimization.lean`](Papers/arxiv_2102_02970/DistanceOptimization.lean):
  - Existence and uniqueness of the calibrated maximum backhaul distance $\bar{d}_{\mathrm{out}} > 0$ solving $P_{qn}(\bar{d}_{\mathrm{out}}) = \epsilon$ (`Section IV.B`, lines 511–512, `existsUnique_outageDist`) and infeasibility when co-located outage already meets $\epsilon$ (`Section V`, line 648, `backhaulOutageProb_gt_of_colocated_ge`).
  - Full chain-rule partial derivatives and end-to-end Lebesgue-integral stationarity equivalences for `distLagrangian` (`eqs. 26–27`, `distLagrangian_hasDerivAt_x/y`, `distLagrangian_cellAvgAccessRate_stationary_x_iff/y_iff`).
  - Concrete counterexample (`a4CoeffPrinted_ne_a4Coeff`) witnessing the typographical substitution in printed $A_4$ (`eq. 22`, lines 412–416), automatic 2D integrability of $A_1 \cdot f_q$ (`integrableOn_a1Weight_mul_traffic`), and joint non-vacuity witnesses for both Lagrangian stationarity theorems and $\bar{d}_{\mathrm{out}}$ calibration.
- [`Papers/arxiv_2102_02970.lean`](Papers/arxiv_2102_02970/): Root export module.

## Formalization Notes

- **Copy-paste substitution in $A_4$ (`main.tex`, lines 412–416, `eq. 22`, `arXiv:2102.02970v2`)**: In the compiled formula for $A_4$, the exponent argument $\mathbb{E}_{\tilde{x}_k, \tilde{y}_k}\{R_{qk}^{(a)}(\mathbf{x}, \mathbf{y})\}$ inside the prefactor $\exp(K \frac{\omega}{\omega_c} (\cdots))$ was overwritten by $\exp(-(\eta_1^2/\eta_2^2 + (J_{1_{qm}}(\mathbf{x}, \mathbf{y}))^2/2))$, whereas differentiating $\sum_{n \ne m} \lambda_n P_{qn}$ by the chain rule produces the same prefactor argument $\bar{R}_q = \mathbb{E}_{\tilde{x}_k, \tilde{y}_k}\{R_{qk}^{(a)}(\mathbf{x}, \mathbf{y})\}$ as in $A_2$ (`eq. 20`, line 378). The formalization records the literal printed expression as `Papers.arxiv_2102_02970.a4CoeffPrinted`, proves that it strictly disagrees with the chain-rule derivative coefficient `a4Coeff` on a concrete admissible network (`Papers.arxiv_2102_02970.a4CoeffPrinted_ne_a4Coeff`), and proves all downstream chain-rule derivative and stationarity results (`directLagrangian_hasDerivAt_x/y`, `directLagrangian_cellAvgAccessRate_stationary_x_iff/y_iff`) using the chain-rule-consistent coefficient `a4Coeff`.
- **Notation disambiguations (`main.tex`, lines 101, 119, 242, 683, `arXiv:2102.02970v2`)**:
  - Line 101 prints ${\bf w}_{qnk} \in \mathbb{C}^N$ for the per-RRH precoding vector, whereas line 95 and the concatenated column ${\bf v}_{qk} \in \mathbb{C}^{NM}$ use $M$ antennas per RRH (${\bf w}_{qnk} \in \mathbb{C}^M$). `zfPrecoder` is typed directly on `Matrix (Fin (N * M)) (Fin K) ℂ`.
  - Equation (4) (line 119) defines $R_{qn}^{(b)}$ as the ergodic expectation over fading power $|\bar{g}_{qn}|^2$, whereas the outage probability event in `eq. 11b` (line 242) and `eq. 28` (line 683) evaluates the instantaneous fading realization $\log(1 + \rho_c |\bar{g}_{qn}|^2 \bar{\ell}_q)$. `BackhaulOutage.lean` formalizes both explicitly as `backhaulAvgRate` and `backhaulInstRate`.
- **Empirical simulations and heuristic pseudocode**: Numerical Monte Carlo simulation plots (`Section V`, Figures 1–3, Table I) and the heuristic iterative procedure of Algorithm 1 (`Section IV.A`, explicitly noted as sub-optimal in line 493 with no claimed convergence theorem) are numerical/algorithmic experiments rather than mathematical theorems.
