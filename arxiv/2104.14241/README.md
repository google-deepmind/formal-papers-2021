# Integral Line-of-Sight Path Following Control of Magnetic Helical Microswimmers Subject to Step-Out Frequencies

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2104.14241v1` in `namespace Papers.arxiv_2104_14241`, verified
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Six statement
discrepancies in the compiled `arXiv:2104.14241v1` manuscript (detailed in
`## Formalization Notes` below) are refuted by explicit genuine-carrier counterexamples and
formalized in their exact repaired forms.

## Source & Attribution

- **Title**: *Integral Line-of-Sight Path Following Control of Magnetic Helical Microswimmers Subject to Step-Out Frequencies*
- **Author(s)**: Alireza Mohammadi, Mark W. Spong
- **Copyright**: Copyright © 2021 Alireza Mohammadi, Mark W. Spong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.14241 (`arXiv:2104.14241v1`); DOI: https://doi.org/10.1016/j.automatica.2021.109554; Automatica, Volume 128, June 2021, 109554
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, proposition, corollary, analytical remark, and parameter condition in
`microIFAC.tex` (`arXiv:2104.14241v1`) is formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms
and zero unproved conjecture hypotheses (with the six compiled statement discrepancies below
explicitly refuted by counterexample and proved in their exact repaired forms):

- **Section 2 (`Model.lean`, `ILOSDynamics.lean`, `PathFollowing.lean`)**: Resistive-force-theory 3D
  body-frame and world-frame viscous mobility and propulsion matrices (`HelicalMicroswimmer`,
  `worldD`, `worldE`) over `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, explicit axial propulsion gain
  formula (`HelicalMicroswimmer.e11_eq_formula`), orientation-free 3D dynamics reduction under
  helical-axis alignment (`prop_mahoney_equiv_dynamics`), planar disturbance velocity decomposition
  (`worldD_mulVec_planar_decomp`), gravity-compensated planar feedforward control
  (`prop_mahoney_feedforward`, `prop_mahoney_feedforward_norm`, `prop_mahoney_feedforward_abs_norm`,
  `exists_so3_planar_frame`, `prop_mahoney_feedforward_atan2`), and `Real.arctan2` polar coordinates
  (`polarAngle`).
- **Section 3 (`ILOSDynamics.lean`)**: Orthonormal straight-line path frame (`pathDir`,
  `pathDirPerp`, `rotMat2D`), target line `straightLine`, cross-track error `crossTrackError`,
  along-track projection `alongTrackPos`, and polar coordinate identities
  (`crossTrackError_eq_norm_mul_sin`, `alongTrackPos_eq_norm_mul_cos`, `mem_straightLine_iff`).
- **Section 4.1 (`ILOSDynamics.lean`, `ILOSStability.lean`)**: Integral line-of-sight (ILOS)
  reference vector field and dynamic integrator (`ilosRefField`, `ilosIntegratorDrift`), integrator
  anti-windup limits as $\varepsilon \to \pm\infty$ (`tendsto_ilosIntegratorDrift_atTop`,
  `tendsto_ilosIntegratorDrift_atBot`), nominal unconstrained feedback (`nominalControl`,
  `closedLoop_velocity_eq`, `hasDerivAt_crossTrackError_closedLoop`,
  `hasDerivAt_alongTrackPos_closedLoop`), cross-track state-space matrices and exact spectral
  identities (`crossTrackH_minEigenvalue`, `symPartBP_maxEigenvalue`), quadratic Lyapunov
  exponential decay (`prop_los_ges`), steady-state velocity convergence
  (`prop_los_steady_state_velocity`, `prop_los_steady_state_velocity_of_disturb_zero`),
  class-$\mathcal{KL}$ / $\mathcal{K}_\infty$ input-to-state stability and ultimate disturbance
  balls (`prop_los_iss`, `prop_los_ultimate_ball_general`, `prop_los_ultimate_ball_repaired`,
  `practical_stabilization_crossTrackError`, `not_exists_posDef_repaired_ball_of_eq_gain`),
  straight-line path forward invariance and steady-state speed (`corr_invariance_set`,
  `corr_invariance_speed`, `corr_invariance_exists_traj`), and scaled characteristic polynomial and
  explicit design-parameter Lyapunov conditions (`gamma_eigenvalue_quadratic`,
  `exists_lyapunov_of_param_cond`, `exists_lyapunov_repaired_ball_of_param_cond`).
- **Section 4.2 (`ODSControl.lean`, `ODSRegularity.lean`, `PathFollowing.lean`)**: Permissible
  velocity set under step-out saturation (`permissibleVelocities`) and exact reduction of the
  optimal decision strategy (ODS) velocity-tracking problem to a two-dimensional trust-region
  subproblem (`isMinOn_odsVelocityObj_iff_odsControlObj`, `isMinOn_odsControlObj_iff_trQuadModel`),
  necessary and sufficient KKT conditions (`ods_trs_kkt_iff`, `ods_trs_kkt_odsControlObj_iff`),
  explicit interior and boundary diagonal TRS solutions and secular quartic equivalence
  (`prop_trsSol_interior`, `norm_odsOptimalControl_lt_iff`, `prop_trsSol_boundary`,
  `secular_eq_iff_quartic_repaired`), global Lipschitz continuity and interval absolute continuity
  for all positive diagonal weights $q_1, q_2 > 0$ (`lipschitzWith_odsOptimalControl`,
  `lipschitzWith_odsILOSFeedback`, `absolutelyContinuousOnInterval_odsILOSFeedback`), the
  closed-form isotropic saturation law together with Lebesgue-almost-everywhere $C^\infty$
  smoothness (`isotropicODSControl`, `prop_trsSol_isotropic`,
  `contDiffAt_isotropicODSILOSFeedback_of_norm_ne`, `ae_contDiffAt_isotropicODSILOSFeedback`,
  `absolutelyContinuousOnInterval_isotropicODSControl`), and global existence, uniqueness,
  step-out saturation, and interval absolute continuity of closed-loop ODS-ILOS trajectories
  (`existsUnique_odsILOSClosedLoop_traj`, `odsILOSClosedLoopField_eq_unconstrained_of_norm_lt`).
- **Section 5 (`PathFollowing.lean`)**: Physical instantiation of `HelicalMicroswimmer` on the
  corn-syrup helical swimmer geometry (`prototypeSwimmer`, `prototypeSwimmer_e11_eq`), algebraic
  verification of the reported simulation parameter inequality (`simulation_params_satisfy_stabCond2`),
  and joint closed-loop synthesis (`prototypeSwimmer_endToEnd_lfc`). Empirical ODE trajectory plots
  (Figures 4–5) are numerical simulation illustrations rather than mathematical theorems.

## Formalization Notes

Six statement discrepancies in `arXiv:2104.14241v1` (`microIFAC.tex`) are refuted by explicit
genuine-carrier counterexamples in `Papers.arxiv_2104_14241` and formalized in their exact
repaired forms (zero downstream results are omitted):

- Eq. (10) in Proposition 2.4 (`microIFAC.tex:471-477`, `arXiv:2104.14241v1`):
  `Papers.arxiv_2104_14241.unrepaired_fdfwdMag_sign_counterexample` (repaired unconditionally in
  `Papers.arxiv_2104_14241.prop_mahoney_feedforward_abs_norm` and
  `Papers.arxiv_2104_14241.prop_mahoney_feedforward_atan2`).
- Eqs. (31) and (32) (`microIFAC.tex:789-816`, `arXiv:2104.14241v1`):
  `Papers.arxiv_2104_14241.unrepaired_los3_chainRule_counterexample` (exact derivatives proved in
  `Papers.arxiv_2104_14241.hasDerivAt_crossTrackError_closedLoop` and
  `Papers.arxiv_2104_14241.hasDerivAt_alongTrackPos_closedLoop`).
- Proposition 4.3 ultimate-ball radius (`microIFAC.tex:885-887, 935-939`, `arXiv:2104.14241v1`):
  `Papers.arxiv_2104_14241.unrepaired_prop_los_ultimate_ball_counterexample` and
  `Papers.arxiv_2104_14241.not_exists_posDef_repaired_ball_of_eq_gain` (sharp/repaired bounds
  proved in `Papers.arxiv_2104_14241.prop_los_ultimate_ball_general`,
  `Papers.arxiv_2104_14241.prop_los_ultimate_ball_repaired`, and
  `Papers.arxiv_2104_14241.practical_stabilization_crossTrackError`).
- Section 4.1 scaled characteristic polynomial of $\mathbf{\Gamma}$ and Eq. (42)
  (`microIFAC.tex:960-974`, `arXiv:2104.14241v1`):
  `Papers.arxiv_2104_14241.unrepaired_gamma_poly_counterexample` and
  `Papers.arxiv_2104_14241.unrepaired_stabCond2_counterexample` (repaired in
  `Papers.arxiv_2104_14241.gamma_eigenvalue_quadratic` and
  `Papers.arxiv_2104_14241.exists_lyapunov_of_param_cond`).
- Eq. (48) (`microIFAC.tex:1058`, `arXiv:2104.14241v1`):
  `Papers.arxiv_2104_14241.unrepaired_odsVecG_sign_counterexample` (repaired via `odsVecG` in
  `Papers.arxiv_2104_14241.odsControlObj_eq_two_mul_trQuadModel` and
  `Papers.arxiv_2104_14241.isMinOn_odsControlObj_iff_trQuadModel`).
- Proposition 4.5 "only if" necessity of isotropic weights and Eq. (57)
  (`microIFAC.tex:1111, 1153`, `arXiv:2104.14241v1`):
  `Papers.arxiv_2104_14241.anisotropic_odsILOSFeedback_counterexample` and
  `Papers.arxiv_2104_14241.unrepaired_quartic_counterexample` (repaired in
  `Papers.arxiv_2104_14241.lipschitzWith_odsILOSFeedback`,
  `Papers.arxiv_2104_14241.absolutelyContinuousOnInterval_odsILOSFeedback`,
  `Papers.arxiv_2104_14241.prop_trsSol_isotropic`, and
  `Papers.arxiv_2104_14241.secular_eq_iff_quartic_repaired`).

Details of each discrepancy and repair:

1. **Proposition 2.4 (Eq. (10), `microIFAC.tex:471-477`, `arXiv:2104.14241v1`)**:
   Because $\arctan$ takes values in $(-\pi/2, \pi/2)$, when a swimmer with $e_{11} > 0$ and
   $0 < a_1 < a_2$ commands a slow downward velocity slower than axial free-fall ($\alpha = \pi$,
   $0 < |\mathbf{v}^{\mathrm{d}}| < \frac{1}{a_1}|\mathbf{f}_{\mathrm{d}}|$, with
   $|\mathbf{v}^{\mathrm{d}}| + \frac{1}{a_2}|\mathbf{f}_{\mathrm{d}}|\cos\alpha \neq 0$),
   Eq. (9) gives $\Psi = 0$ while the right-hand side of Eq. (10) is
   strictly negative and cannot equal the Euclidean norm $|\mathbf{u}| \ge 0$ of any vector
   $\mathbf{u} \in \mathbb{R}^3$. `unrepaired_fdfwdMag_sign_counterexample` (`PathFollowing.lean`)
   exhibits this on `prototypeSwimmer`. The signed axial frequency $\Omega = \mathrm{feedforwardSpeed}$
   satisfies $|\mathbf{u}| = |\Omega|$ unconditionally (`prop_mahoney_feedforward_abs_norm`, and
   `prop_mahoney_feedforward_norm` when $\Omega \ge 0$), achieves $\dot{\mathbf{p}} = \mathbf{v}^{\mathrm{d}}$
   (`prop_mahoney_feedforward` in `Model.lean`), and extends unconditionally across all quadrants via
   `Real.arctan2` (`feedforwardAngleAtan2`, `prop_mahoney_feedforward_atan2` in `PathFollowing.lean`).

2. **Section 4.1 Cross-Track Derivative Scaling (Eqs. (30)–(32), `microIFAC.tex:789-816`, `arXiv:2104.14241v1`)**:
   Differentiating $\varepsilon = \hat{\mathbf{e}}_{\theta_{\mathrm{r}}}^{\perp\top}\mathbf{p}$ and
   $z = \hat{\mathbf{e}}_{\theta_{\mathrm{r}}}^\top\mathbf{p}$ directly along
   $\dot{\mathbf{p}} = e_{11}\mathbf{v}^{\mathrm{d}} + \mathbf{d}_\mu$ ($\hat{e}_{11} = 1$,
   $\hat{\mathbf{d}}_\mu = \mathbf{0}$) gives
   $\dot{\varepsilon} = -e_{11}\alpha_{\mathrm{d}}\varepsilon - e_{11}\alpha_{\mathrm{d}}\sigma_0 s + d_\mu^\perp$
   and $\dot{z} = e_{11}\alpha_{\mathrm{d}}\Delta_{\mathrm{LOS}} + d_\mu^\parallel$; the displayed
   equations multiply the disturbance projections by $\alpha_{\mathrm{d}}$, and Eq. (32)
   additionally omits $e_{11}$ on the linear $\varepsilon, s$ terms.
   `unrepaired_los3_chainRule_counterexample` (`PathFollowing.lean`) verifies this discrepancy on
   `prototypeSwimmer`, `hasDerivAt_crossTrackError_closedLoop` and
   `hasDerivAt_alongTrackPos_closedLoop` (`ILOSDynamics.lean`) prove the exact physical derivatives,
   and `crossTrackDrift` (`ILOSStability.lean`) parameterizes the linear decay rate $\gamma$ and
   disturbance gain $\kappa$ so both the physical closed loop ($\gamma = e_{11}\alpha_{\mathrm{d}}$,
   $\kappa = 1$) and the normalized state-space system ($\gamma = \alpha_{\mathrm{d}}$,
   $\kappa = \alpha_{\mathrm{d}}$) are covered uniformly.

3. **Proposition 4.3 Ultimate Disturbance Ball (`microIFAC.tex:885-887, 935-939`, `arXiv:2104.14241v1`)**:
   In Eq. (39), the cross term
   $2\alpha_{\mathrm{d}}\mathbf{x}^\top\mathbf{P}\mathbf{d}_\mu^\perp$ with
   $\mathbf{d}_\mu^\perp = [d_\mu^\perp, 0]^\top$ involves the first column of $\mathbf{P}$ with
   factor $2\alpha_{\mathrm{d}}$ ($2\alpha_{\mathrm{d}}\sqrt{p_{11}^2 + p_{12}^2}$), whereas line
   936 bounds it by $\alpha_{\mathrm{d}}\sqrt{p_{12}^2 + p_{22}^2}$. Moreover, for
   Eq. (34) ($\kappa = \gamma = \alpha_{\mathrm{d}}$),
   $\lambda_{\min}(\mathbf{\Gamma}) \le \Gamma_{00} = 2\alpha_{\mathrm{d}} p_{11} \le 2\alpha_{\mathrm{d}}\sqrt{p_{11}^2 + p_{12}^2}$
   (`not_exists_posDef_repaired_ball_of_eq_gain`), and a constant-disturbance equilibrium of
   Eq. (34) can stay strictly outside
   $\mathcal{B}_{d^\ast \lambda_{\max}(\mathbf{P}) / \lambda_{\min}(\mathbf{P})}(\mathbf{0})$ while
   satisfying all assumptions of Proposition 4.3 (`unrepaired_prop_los_ultimate_ball_counterexample`
   at $\alpha_{\mathrm{d}} = k_{\mathrm{d}} = 1/5$, $\sigma_0 = 1/100$, $\Delta_{\mathrm{LOS}} = 10$,
   $\mathbf{P} = \mathbf{I}_2$, $d^\ast = 1$, $d_\mu^\perp = 24/25 < 1$). In `ILOSStability.lean`,
   `prop_los_iss` proves ISS under the GES condition alone, `prop_los_ultimate_ball_general`
   establishes finite-time entry into every open ball of radius exceeding
   $\sqrt{\lambda_{\max}(\mathbf{P})/\lambda_{\min}(\mathbf{P})}\frac{2\kappa\sqrt{p_{11}^2+p_{12}^2}}{c_3}d_{\sup}$,
   `practical_stabilization_crossTrackError` establishes practical stabilization of the cross-track
   error, and `prop_los_ultimate_ball_repaired` recovers the radius
   $d^\ast \lambda_{\max}(\mathbf{P})/\lambda_{\min}(\mathbf{P})$ when
   $\lambda_{\min}(\mathbf{\Gamma}) > \frac{p_{12} + \sqrt{p_{12}^2 + p_{22}^2}}{\Delta_{\mathrm{LOS}}} + 2\kappa\sqrt{p_{11}^2 + p_{12}^2}$
   (realizable whenever $\kappa < \gamma$; see `exists_lyapunov_repaired_ball_of_param_cond`).

4. **Section 4.1 Scaled Characteristic Polynomial of $\mathbf{\Gamma}$ and Parameter Inequality (Eq. (42), `microIFAC.tex:960-974`, `arXiv:2104.14241v1`)**:
   In the printed quadratic $P(\lambda)$, the linear coefficient swaps the factors multiplying
   $k_{\mathrm{d}}/\alpha_{\mathrm{d}}$ and $\sigma_0$, and the constant term omits
   $\frac{k_{\mathrm{d}}}{\alpha_{\mathrm{d}}}\frac{p_{11}p_{22}}{p_{12}^2}$ while mis-scaling
   $p_{22}/p_{12}$. Furthermore, Eq. (42) holds as $\alpha_{\mathrm{d}}, k_{\mathrm{d}} \to 0^+$,
   whereas Eq. (36) requires
   $\lambda_{\min}(\mathbf{\Gamma}) > (p_{12} + \sqrt{p_{12}^2 + p_{11}^2})/\Delta_{\mathrm{LOS}} > (\sqrt{2} - 1)p_{11}/\Delta_{\mathrm{LOS}}$
   while $\lambda_{\min}(\mathbf{\Gamma}) \le 2\alpha_{\mathrm{d}} p_{11}$.
   `unrepaired_gamma_poly_counterexample` and `unrepaired_stabCond2_counterexample`
   (`PathFollowing.lean`) refute both formulas under positive design parameters and positive-definite
   $\mathbf{P}, \mathbf{\Gamma}$; `gamma_eigenvalue_quadratic` and `exists_lyapunov_of_param_cond`
   (`ILOSStability.lean`) establish the exact polynomial and design-parameter sufficiency.

5. **Section 4.2 ODS Linear Gradient Sign (Eq. (48), `microIFAC.tex:1058`, `arXiv:2104.14241v1`)**:
   Half the cross term of
   $(e_{11}\mathbf{u} + (\mathbf{d}_\mu - \mathbf{v}^{\mathrm{d}}))^\top\mathbf{Q}(e_{11}\mathbf{u} + (\mathbf{d}_\mu - \mathbf{v}^{\mathrm{d}}))$
   is $+e_{11}\mathbf{Q}(\mathbf{d}_\mu - \mathbf{v}^{\mathrm{d}}) = +\frac{\mathbf{A}_\mu}{e_{11}}(\mathbf{d}_\mu - \mathbf{v}^{\mathrm{d}})$;
   the extra minus sign in Eq. (48) negates the unconstrained minimizer.
   `unrepaired_odsVecG_sign_counterexample` (`ODSRegularity.lean`) refutes the negated gradient at
   $\mathbf{Q} = \mathbf{I}_2, e_{11} = 1, \Omega_{\mathrm{SO}} = 2, \mathbf{d}_\mu = \mathbf{0}, \mathbf{v}^{\mathrm{d}} = [1, 0]^\top$,
   while `odsVecG` uses the exact sign $+e_{11}\mathbf{Q}(\mathbf{d}_\mu - \mathbf{v}^{\mathrm{d}})$
   for `odsControlObj_eq_two_mul_trQuadModel`, `isMinOn_odsControlObj_iff_trQuadModel`,
   `prop_trsSol_interior` (`ODSControl.lean`), and `prop_trsSol_isotropic` (`ODSRegularity.lean`).

6. **Proposition 4.5 Necessity of Isotropic Weights & Secular Quartic Scaling (Eq. (57), `microIFAC.tex:1111, 1153`, `arXiv:2104.14241v1`)**:
   For *all* $q_1 > 0$ and $q_2 > 0$ (including anisotropic $q_1 \neq q_2$),
   $\mathbf{A}_\mu = e_{11}^2\mathrm{diag}\{q_1, q_2\}$ is strongly convex on $\{|\mathbf{u}| \le \Omega_{\mathrm{SO}}\}$,
   so $\mathbf{G} \mapsto \mathbf{u}^\ast(\mathbf{G})$ is globally Lipschitz with constant
   $\frac{1}{e_{11}^2 \min(q_1, q_2)}$, and $\mathbf{u}^\ast(\mathbf{p}, s)$ preserves absolute
   continuity on every compact interval (`anisotropic_odsILOSFeedback_counterexample`,
   `lipschitzWith_odsOptimalControl`, `lipschitzWith_odsILOSFeedback`,
   `absolutelyContinuousOnInterval_odsILOSFeedback` in `ODSRegularity.lean`). Moreover, clearing
   denominators in Eq. (51) divides by $\Omega_{\mathrm{SO}}^2$, so the linear and
   constant terms of Eq. (57) require factors $1/\Omega_{\mathrm{SO}}^2$ and
   $G_{1\mu}^2/\Omega_{\mathrm{SO}}^2$ (`unrepaired_quartic_counterexample` in `ODSRegularity.lean`,
   `secular_eq_iff_quartic_repaired` in `ODSControl.lean`).

## File Layout

| File | Contents |
| :--- | :--- |
| `Papers/arxiv_2104_14241.lean` | Top-level umbrella exporting all modules |
| `Papers/arxiv_2104_14241/Model.lean` | 3D RFT swimmer dynamics, orientation-free kinematic reduction, and planar gravity-compensated feedforward control |
| `Papers/arxiv_2104_14241/ILOSDynamics.lean` | Straight-line path coordinates, ILOS reference vector field, integrator anti-windup limits, and unconstrained closed-loop derivatives |
| `Papers/arxiv_2104_14241/ILOSStability.lean` | Cross-track state-space stability, Lyapunov GES/ISS/ultimate-ball theorems, path invariance, and design-parameter conditions |
| `Papers/arxiv_2104_14241/ODSControl.lean` | ODS trust-region QP reduction, KKT equivalence, and diagonal TRS secular/quartic analysis |
| `Papers/arxiv_2104_14241/ODSRegularity.lean` | Global Lipschitz & AC regularity for positive diagonal weights, isotropic saturation law, closed-loop trajectory existence/uniqueness, and Section 4.2 counterexamples |
| `Papers/arxiv_2104_14241/PathFollowing.lean` | 3D `SO(3)` planar frame, `atan2` feedforward law, Lebesgue-a.e. $C^\infty$ smoothness, corn-syrup swimmer synthesis, and Sections 2 and 4.1 counterexamples |
