# Formalization of `arXiv:2107.11701v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Min-Jhe Lu, Wenrui Hao, Chun Liu, John Lowengrub, and Shuwang Li,
*Nonlinear simulation of vascular tumor growth with chemotaxis and the control of necrosis*,
`arXiv:2107.11701v2` (Journal of Computational Physics 459 (2022), 111153).

All definitions and theorems are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Nonlinear simulation of vascular tumor growth with chemotaxis and the control of necrosis*
- **Author(s)**: Min-Jhe Lu, Wenrui Hao, Chun Liu, John Lowengrub, Shuwang Li
- **Copyright**: Copyright © 2021 Min-Jhe Lu, Wenrui Hao, Chun Liu, John Lowengrub, Shuwang Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11701 (`arXiv:2107.11701v2`); DOI: https://doi.org/10.1016/j.jcp.2022.111153; Journal of Computational Physics Volume 459, 15 June 2022, 111153
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical derivations, reformulations, linear stability results,
and numerical-analysis identities in Sections 2–5, Section 6.1 (temporal convergence rate $C_n$),
and Appendices A–D of `tumor.tex`:

- **Section 2–4 (Model & Non-dimensionalization)** — `Papers/arxiv_2107_11701/Model.lean`:
  Chemo-Darcy velocity and mass conservation in arbitrary dimension $d$, quasi-steady scaling
  ($L, \lambda_\chi, p_s, \varepsilon$), dimensionless nutrient and pressure PDEs, the modified
  pressure transformation $\bar{p} = \tilde{p} + (\mathcal{P} - \tilde{\chi}_\sigma)\tilde{\sigma}
  - \mathcal{P}\mathcal{A} \frac{\tilde{\mathbf{x}}\cdot\tilde{\mathbf{x}}}{2d}$ proving
  $\Delta \bar{p} = 0$, transformed boundary conditions on $\Gamma_0$ and $\Gamma(t)$, normal
  velocity $V$, and a concrete smooth counterexample and repair for the dimensional pressure PDE
  (`tumor.tex:266`).
- **Section 4.1–4.3 (Boundary Integral Reformulation)** — `Papers/arxiv_2107_11701/BoundaryIntegral.lean`:
  Planar modified Helmholtz ($G = \frac{1}{2\pi} K_0(r)$) and Laplace ($\Phi = \frac{1}{2\pi}\ln(1/r)$)
  single- and double-layer potential operators, annular Green's representation theorems for
  $\Delta \sigma = \sigma$ and $\Delta p = 0$, jump-limit derivations of the $2 \times 2$
  boundary integral operator systems for nutrient and pressure, and unconditional circle /
  concentric-annulus verifications of layer potentials, jump limits, and both annular BIM
  representations.
- **Section 5 & Appendix A, Part 1 (Linear Stability — Nutrient Field)** — `Papers/arxiv_2107_11701/LinearStability.lean`:
  Polar-coordinate modified Helmholtz and Laplace PDEs verified on radial and $l$-th mode
  solutions, modified Bessel derivative recurrences, strict positivity of denominators $D_A, D_B$,
  unique linear solutions $(A_1, A_2)$ and $(B_1, B_2)$, Wronskian reduction via
  $I_0 K_1 + I_1 K_0 = 1/R$, exact $R_0 \to 0^+$ and $\beta \to +\infty$ limits, and
  first-order boundary traces via `HasDerivAt` at $\delta = 0$.
- **Section 5 & Appendix A, Part 2 (Linear Stability — Pressure, Growth & Limits)** — `Papers/arxiv_2107_11701/StabilityGrowth.lean`:
  First-order linearizations of perturbed-circle curvature $\kappa$ and normal projection
  $\mathbf{n}\cdot\mathbf{x}$, unique pressure coefficients $(C_1, C_2)$ and $(D_1, D_2)$,
  exact repaired expressions for $p(r)$, $p|_{\Gamma_0}$, $(\partial p/\partial n)|_\Gamma$,
  evolution rates $dR/dt$, $\delta^{-1} d\delta/dt$, $(\delta/R)^{-1} d(\delta/R)/dt$,
  critical apoptosis $\mathcal{A}_c$ and stability regime equivalences, exact recovery of the
  Cristini et al. (2003/2010) formulas as $R_0 \to 0^+$ then $\beta \to +\infty$, and formal
  counterexamples for the three chemotaxis-term discrepancies in Section 5 and Appendix A.
- **Appendices B–D, Algorithm 1 & Section 6.1 (Numerical Discretization)** — `Papers/arxiv_2107_11701/NumericalDiscretization.lean`:
  Parametric curve geometry, Kress logarithmic singularity splitting for single- and double-layer
  kernels, exactness of Kress logarithmic quadrature on trigonometric polynomials, $C^2$
  double-layer diagonal limits (and unit-circle counterexample for the Appendix B diagonal limit), $\theta$–$L$
  interface evolution equations, equal-arclength tangential velocity $T(\alpha, t)$, genuine
  principal-value periodic Hilbert transform action $\mathcal{H}[\partial_\alpha^3 e^{ik\alpha}]
  = -|k|^3 e^{ik\alpha}$ for the small-scale decomposition, semi-implicit linear-propagator
  integrating factor and Duhamel formula, second-order Adams–Bashforth and trapezoidal exactness,
  closed-curve interface reconstruction, and the temporal convergence rate formula $C_n$.

Section 6 (Figs. 4–14) additionally reports empirical nonlinear simulation plots and GMRES
iteration count tables; its analytical content—the temporal convergence-rate identity $C_n$ from
Section 6.1 and comparison with linear theory—is formalized in `NumericalDiscretization.lean` and
`StabilityGrowth.lean`.

## Reusable Library Modules Added

Three reusable numerical-analysis modules were added to `PaperLib/` under standard Lean
axioms:
- `PaperLib/NumericalAnalysis/BoundaryElement/ModifiedHelmholtzKernel.lean`: planar modified
  Helmholtz fundamental solution $\frac{1}{2\pi} K_0(\|z\|)$, regularity, Euclidean layer kernels,
  and distributional identity $\Delta G - G = -\delta$.
- `PaperLib/NumericalAnalysis/BoundaryElement/AnnulusGreenIdentity.lean`: flux-divergence
  Green's theorem on annular domains and Laplace and modified Helmholtz Green's third identities
  on Jordan and annular domains.
- `PaperLib/NumericalAnalysis/Quadrature/KressLogarithmic.lean`: Kress's logarithmic quadrature
  weights and spectral exactness on trigonometric polynomials of degree $\le m$.

## Formalization Notes

During formalization of `tumor.tex` (`arXiv:2107.11701v2`), five mathematical discrepancies were
identified and repaired, and one implicit geometric domain restriction was made explicit. Each
discrepancy is accompanied by a formal counterexample and its repaired theorem proved under
standard Lean axioms in `namespace Papers.arxiv_2107_11701`.

1. **Omitted factor $\lambda / D$ in the dimensional pressure PDE (`tumor.tex:266`, Section 2)**:
   - *Manuscript statement*: Combining Chemo-Darcy's law $\mathbf{u} = -\mu \nabla p + \chi_\sigma \nabla \sigma$ (`tumor.tex:256`) with mass conservation $\nabla \cdot \mathbf{u} = \lambda_M \sigma / \sigma_\infty - \lambda_A$ (`tumor.tex:261`), the paper writes
     $$-\mu \Delta p = \left(\frac{\lambda_M}{\sigma^\infty} - \chi_\sigma\right) \sigma - \lambda_A.$$
   - *Discrepancy*: Taking the divergence gives $-\mu \Delta p + \chi_\sigma \Delta \sigma = \frac{\lambda_M}{\sigma^\infty} \sigma - \lambda_A$, and even under the quasi-steady balance $D \Delta \sigma = \lambda \sigma$, eliminating $\Delta \sigma$ yields
     $$-\mu \Delta p = \left(\frac{\lambda_M}{\sigma^\infty} - \chi_\sigma \frac{\lambda}{D}\right) \sigma - \lambda_A.$$
     The missing factor $\lambda / D = L^{-2}$ is restored during non-dimensionalization, so the dimensionless pressure PDE (`tumor.tex:346`) is exact.
   - *Formalization*: Counterexample in `Papers.arxiv_2107_11701.dimensional_pressure_erratum_counterexample`; repaired dimensional identities in `Papers.arxiv_2107_11701.dimensional_pressure_pde` and `Papers.arxiv_2107_11701.dimensional_pressure_pde_quasiSteady` (`Model.lean`).

2. **Spurious $-\frac{R_0}{R}(A_1 I_1(R_0) - A_2 K_1(R_0))$ inside the $\chi_\sigma$ terms of $D_1, D_2$, $(\partial p/\partial n)|_\Gamma$, $(\delta/R)^{-1} d(\delta/R)/dt$, and $\mathcal{A}_c$ (`tumor.tex:719, 737, 773, 805, 1445, 1448, 1460, 1475, 1545, 1560`, Section 5 & Appendix A)**:
   - *Manuscript statement*: When solving Eqs. `(86)` and `(88)` (`tumor.tex:1409, 1427`) for $D_1$ and $D_2$, the paper multiplies $-\chi_\sigma$ by
     $$A_1 I_1(R) - A_2 K_1(R) + B_1 I_l(R) + B_2 K_l(R) - \left(A_1 I_1(R_0) - A_2 K_1(R_0)\right)\frac{R_0}{R}$$
     and propagates this extra $-\frac{R_0}{R}(A_1 I_1(R_0) - A_2 K_1(R_0))$ subtraction into $p$, $p|_{\Gamma_0}$, $(\partial p/\partial n)|_\Gamma$, $\delta^{-1} d\delta/dt$, $(\delta/R)^{-1} d(\delta/R)/dt$, and $\mathcal{A}_c$.
   - *Discrepancy*: By the unnumbered display following Eq. `(88)` (`tumor.tex:1437`), $C_2 = \mathcal{P}(A_1 I_1(R_0) - A_2 K_1(R_0)) R_0 - \frac{\mathcal{P}\mathcal{A}}{2} R_0^2$ has no $\chi_\sigma$ dependence. Subtracting $C_2 / R$ from the right-hand side of Eq. `(86)` therefore modifies only the $\mathcal{P}$ term, leaving the $-\chi_\sigma$ factor as $A_1 I_1(R) - A_2 K_1(R) + B_1 I_l(R) + B_2 K_l(R)$ without $-\frac{R_0}{R}(A_1 I_1(R_0) - A_2 K_1(R_0))$. Whenever $R_0 > 0$, $\chi_\sigma \ne 0$, and $A_1 I_1(R_0) - A_2 K_1(R_0) \ne 0$, the printed $(D_1, D_2)$ fails Eq. `(86)`. At $\chi_\sigma = 0$ (such as the Cristini et al. benchmark in Fig. 2), the printed and exact formulas coincide.
   - *Formalization*: Counterexample in `Papers.arxiv_2107_11701.paper_coeffD_erratum_counterexample`; exact agreement at $\chi_\sigma = 0$ in `Papers.arxiv_2107_11701.paperCoeffD_eq_of_chi_zero` and `Papers.arxiv_2107_11701.paperShapeGrowthRate_eq_of_chi_zero`; exact repaired formulas in `Papers.arxiv_2107_11701.pressure_perturbed_system_iff`, `Papers.arxiv_2107_11701.outerPressureFlux_exact_eq`, `Papers.arxiv_2107_11701.shapeGrowthRate_eq_expanded`, and `Papers.arxiv_2107_11701.criticalApoptosis_eq_expanded` (`StabilityGrowth.lean`).

3. **Wrong radial factor in the $\chi_\sigma$ term of $p(r)$ and $p|_{\Gamma_0}$ (`tumor.tex:719, 1460`, Section 5 & Appendix A)**:
   - *Manuscript statement*: In $p(r)$ (`tumor.tex:1460`), the $\chi_\sigma$ contribution is multiplied by $\frac{(R_0 r)^l - R^{2l}(R_0/r)^l}{R^{2l} + R_0^{2l}}$ (evaluating to $\frac{R_0^{2l} - R^{2l}}{R^{2l} + R_0^{2l}}$ at $r = R_0$ in `tumor.tex:719`).
   - *Discrepancy*: Substituting the $\chi_\sigma$ terms of $D_1 r^l + D_2 r^{-l}$ yields the Dirichlet–Neumann radial factor $\frac{(R r)^l + (R_0 R)^l (R_0/r)^l}{R^{2l} + R_0^{2l}}$ (evaluating to $\frac{2(R R_0)^l}{R^{2l} + R_0^{2l}}$ at $r = R_0$). The printed factor $\frac{(R_0 r)^l - R^{2l}(R_0/r)^l}{R^{2l} + R_0^{2l}}$ instead vanishes at $r = R$ and has nonzero radial derivative $l / R_0$ at $r = R_0$, violating both boundary conditions.
   - *Formalization*: Counterexample in `Papers.arxiv_2107_11701.paper_chiRadialFactor_erratum_counterexample`; repaired boundary properties and exact pressure formulas in `Papers.arxiv_2107_11701.repairedChiRadialFactor_outer_eq_one`, `Papers.arxiv_2107_11701.hasDerivAt_repairedChiRadialFactor_necrotic_zero`, `Papers.arxiv_2107_11701.perturbedPressure_exact_eq`, and `Papers.arxiv_2107_11701.necroticPressure_exact_eq` (`StabilityGrowth.lean`).

4. **Sign flip in the $\chi_\sigma$ term of $V$ and $\delta^{-1} d\delta/dt$ (`tumor.tex:1497, 1532`, Appendix A)**:
   - *Manuscript statement*: When substituting $-(\partial p/\partial n)|_\Gamma$ into $V$ (`tumor.tex:1497`) and extracting $\delta^{-1} d\delta/dt$ (`tumor.tex:1532`), the paper keeps a minus sign $-\chi_\sigma (\cdots)$ instead of negating the $-\chi_\sigma (\cdots)$ term of $(\partial p/\partial n)|_\Gamma$ (`tumor.tex:1475`) to $+\chi_\sigma (\cdots)$, and then reverts to $+\chi_\sigma (\cdots)$ in $(\delta/R)^{-1} d(\delta/R)/dt$ (`tumor.tex:1545`). Consequently, the printed $\delta^{-1} d\delta/dt - R^{-1} dR/dt$ disagrees with the printed $(\delta/R)^{-1} d(\delta/R)/dt$.
   - *Formalization*: Counterexample in `Papers.arxiv_2107_11701.paper_pertGrowthRate_sign_erratum_counterexample`; repaired identity in `Papers.arxiv_2107_11701.pertGrowthRate_eq_expanded` and `Papers.arxiv_2107_11701.shapeGrowthRate_eq_expanded` (`StabilityGrowth.lean`).

5. **Sign error in the diagonal limit $g_2(\alpha, \alpha)$ of the double-layer kernel (`tumor.tex:1673`, Appendix B, Eq. `(112)`)**:
   - *Manuscript statement*: With outward unit normal $\mathbf{n} = (y_\alpha, -x_\alpha)/s_\alpha$ (`tumor.tex:1576`) and $h(\alpha, \alpha') = \frac{(\mathbf{x}(\alpha) - \mathbf{x}(\alpha')) \cdot \mathbf{n}(\alpha') s_\alpha(\alpha')}{2\pi r}$ (`tumor.tex:1645`), the paper states
     $$g_2(\alpha, \alpha) = \frac{h(\alpha, \alpha)}{r} = +\frac{1}{4\pi} \frac{x_\alpha y_{\alpha\alpha} - x_{\alpha\alpha} y_\alpha}{x_\alpha^2 + y_\alpha^2}.$$
   - *Discrepancy*: Expanding $\mathbf{x}(\alpha) - \mathbf{x}(\alpha') = (\alpha - \alpha') \mathbf{x}'(\alpha') + \frac{1}{2}(\alpha - \alpha')^2 \mathbf{x}''(\alpha') + o((\alpha - \alpha')^2)$ and taking the inner product with $(y_\alpha, -x_\alpha)$ gives $(\mathbf{x}(\alpha) - \mathbf{x}(\alpha')) \cdot (y_\alpha(\alpha'), -x_\alpha(\alpha')) = -\frac{1}{2}(\alpha - \alpha')^2 (x_\alpha y_{\alpha\alpha} - x_{\alpha\alpha} y_\alpha) + o((\alpha - \alpha')^2)$, so the true limit as $\alpha' \to \alpha$ is
     $$\lim_{\alpha' \to \alpha} g_2(\alpha, \alpha') = -\frac{1}{4\pi} \frac{x_\alpha y_{\alpha\alpha} - x_{\alpha\alpha} y_\alpha}{x_\alpha^2 + y_\alpha^2}.$$
     On the counterclockwise unit circle $(\cos \alpha, \sin \alpha)$, the true limit is $-\frac{1}{4\pi}$ (matching $\int_0^{2\pi} \frac{\partial \Phi}{\partial n'} s_\alpha' \, d\alpha' = -\frac{1}{2}$), whereas the printed formula evaluates to $+\frac{1}{4\pi}$.
   - *Formalization*: Counterexample in `Papers.arxiv_2107_11701.paper_g2_diag_erratum_counterexample`; general $C^2$ diagonal limit theorems in `Papers.arxiv_2107_11701.tendsto_auxKernelH_div_chordDist` and `Papers.arxiv_2107_11701.tendsto_mhDoubleLayerG2` (`NumericalDiscretization.lean`).

6. **Geometric domain restriction for the critical-apoptosis stability regimes (Section 5, unnumbered $\mathcal{A}_c$ display following Eq. `(50)`)**:
   - *Context*: Following the unnumbered $\mathcal{A}_c$ display in Section 5 (`tumor.tex:819`), the paper characterizes $\mathcal{A} < \mathcal{A}_c$ as the regime of stable growth and $\mathcal{A} > \mathcal{A}_c$ as the regime of unstable growth for mode $l = 2$ and necrotic radius $R_0 = 0.1$ (Fig. 3).
   - *Clarification*: Factoring the shape perturbation growth rate gives
     $$\left(\frac{\delta}{R}\right)^{-1} \frac{d}{dt}\left(\frac{\delta}{R}\right) = \mathcal{P} \cdot c_{\mathcal{A}}(l, R_0, R) \cdot (\mathcal{A} - \mathcal{A}_c), \qquad c_{\mathcal{A}}(l, R_0, R) = \left(1 - \left(\frac{R_0}{R}\right)^2\right)\left(1 - \frac{2 R_0^{2l}}{R^{2l} + R_0^{2l}}\right)\frac{l}{2} - \left(\frac{R_0}{R}\right)^2.$$
     The stability equivalences $\frac{d}{dt}(\delta/R) < 0 \iff \mathcal{A} < \mathcal{A}_c$ and $\frac{d}{dt}(\delta/R) > 0 \iff \mathcal{A} > \mathcal{A}_c$ hold precisely when $\mathcal{P} > 0$ and $c_{\mathcal{A}}(l, R_0, R) > 0$ (which is satisfied in the thick-rim regime of Fig. 3, e.g. $R_0 = 0.1$). In sufficiently thin viable rims (for instance, $l = 2$, $R_0 = 4/5$, $R = 1$), $c_{\mathcal{A}}(l, R_0, R)$ becomes strictly negative and reverses the $\mathcal{A} < \mathcal{A}_c$ stability inequality.
   - *Formalization*: The explicit hypotheses `0 < P` and `0 < apoptosisCoeff l R_0 R` are included in `Papers.arxiv_2107_11701.shapeGrowthRate_lt_zero_iff` and `Papers.arxiv_2107_11701.shapeGrowthRate_gt_zero_iff`, alongside `Papers.arxiv_2107_11701.shapeGrowthRate_eq_mul_sub_criticalApoptosis`, `Papers.arxiv_2107_11701.shapeGrowthRate_eq_zero_iff`, the reversed thin-rim equivalences `Papers.arxiv_2107_11701.shapeGrowthRate_lt_zero_iff_of_neg` and `Papers.arxiv_2107_11701.shapeGrowthRate_gt_zero_iff_of_neg`, and the witness `Papers.arxiv_2107_11701.apoptosisCoeff_thin_rim_neg` (`StabilityGrowth.lean`).
