# Boussinesq's Equations for (2+1)-Dimensional Surface Gravity Waves in an Ideal Fluid Model

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below apply to the compiled source text of `arXiv:2108.11150v3` (`main.tex`). Each discrepancy is separated on smooth real functions inside `Papers.arxiv_2108_11150` and repaired by an exact asymptotic derivation under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Summary of Statement Discrepancies

1. **Section 2, Eq. `` (line 89) — Surface-tension pressure sign**
   - **Note**: The middle divergence expression writes $-T\,\nabla \cdot (\nabla\eta / (1 + |\nabla\eta|^2)^{1/2})$, whereas the expanded right-hand side prints $+T\frac{(1+\eta_y^2)\eta_{xx}+(1+\eta_x^2)\eta_{yy}-2\eta_x\eta_y\eta_{xy}}{(1+\eta_x^2+\eta_y^2)^{3/2}}$ without the minus sign. Appendix A `` (line 513) restores the minus sign as $-T/\varrho$.
   - **Formalization**: `dimSurfaceTensionPressure` and `dimSurfaceTensionPressure_eq` (`EulerScaling.lean`) retain the `-T` factor; `psurf_rhs_sign_counterexample` separates the two expressions on smooth $\eta(x,y,t) = x^2$ at $(0,0,0)$ for $0 < T$.

2. **Section 2, Eq. `` (line 112) & Appendix A, Eq. `` (lines 517–518) — Transverse scaling inside $\eta_y^2$**
   - **Note**: Under `` ($\tilde{x}=x/L, \tilde{y}=y/l, \tilde{\eta}=\eta/A$), $\eta_y^2 = \frac{A^2}{l^2}\tilde{\eta}_{\tilde{y}}^2 = \alpha^2\gamma\tilde{\eta}_{\tilde{y}}^2$ (using $\alpha=A/H, \gamma=(H/l)^2$), whereas the numerator factor multiplying $\tilde{\eta}_{xx}$ prints $\beta(1 + \alpha^2\beta\tilde{\eta}_y^2)$ instead of $\beta(1 + \alpha^2\gamma\tilde{\eta}_y^2)$.
   - **Formalization**: Both `scaledSurfaceTensionExact` and `scaledSurfaceTensionPaper` are defined in `EulerScaling.lean`, proved equal for $\beta = \gamma$ (`scaledSurfaceTensionPaper_eq_exact_of_eq`), separated for $\beta \ne \gamma$ on smooth $\eta(x,y,t) = x^2 + y$ by `stt_misprint_counterexample`, and shown to share the leading-order approximation `scaledSurfaceTensionApprox` (``).

3. **Section 3, Eq. `` (line 210) — Omitted dispersion parameter $\beta$ in generalized KdV**
   - **Note**: In the dimensionless variables of ``–``, the dispersive term of the unidirectional KdV reduction is $+\frac{1}{6}\beta\eta_{xxx}$, whereas `` prints $+\frac{1}{6}\eta_{xxx}$ with $\beta$ omitted.
   - **Formalization**: `Case1KdV.lean` defines both `case1KdVExactRes` and `case1KdVPaperRes`, derives `case1KdVExactRes` to $O(\beta^2)$ (`case1KdV_unidirectional_system_isBigO`, `case1KdV_unidirectional_avg_isBigO`), and separates the two residuals on smooth $\eta_1(x,t) = x^3, h_1(x) = 0$ whenever $\beta \ne 1$ (`kdvg_beta_misprint_counterexample`).

4. **Section 4, Eq. `` (lines 265–270) & `` (line 377) — Sixth-order dispersion signs and omitted pure-$y$ term**
   - **Note**: Expanding $-\frac{1}{\beta}\phi_z$ at $z = 1 + \alpha\eta$ using $\phi^{(6)} = -\frac{1}{720}z^6(\beta\partial_{xx}+\gamma\partial_{yy})^3 f$ gives $+\frac{1}{120}\beta^2 f_{6x} + \frac{1}{40}\beta\gamma(f_{4x2y} + \frac{\gamma}{\beta}f_{2x4y} + \frac{1}{3}(\frac{\gamma}{\beta})^2 f_{6y})$ and also yields the pure-$y$ second-order nonlinear dispersion term $-\frac{1}{2}\frac{\alpha\gamma^2}{\beta}(\eta f_{3y})_y$. Both `` and `` print minus signs (`-1/120`, `-1/40`) on the sixth-order linear dispersion terms, and `` omits $-\frac{1}{2}\frac{\alpha\gamma^2}{\beta}(\eta f_{3y})_y$.
   - **Formalization**: `Case2Boussinesq.lean` defines `case2Boussinesq1ExactRes`, `case2Boussinesq1PaperRes`, `case2Boussinesq1D1ExactRes`, and `case2Boussinesq1D1PaperRes`, proves the $O(\beta^3)$ derivation (`scaledKinematicRes_case2_isBigO`) and `(1+1)`D reduction (`case2Boussinesq1ExactRes_lift1D`), and separates each discrepancy on smooth profiles (`r7c3_misprint_counterexample`, `r7c3_omitted_y_term_counterexample`, `r7c3_1d_misprint_counterexample`).

5. **Section 4, Eq. `` (lines 273–275) & `` (line 382) — Signs and factor $\frac{1}{2}$ in Case 2 dynamic equation**
   - **Note**: From ``, the $\alpha\gamma$ bracket carries $-\eta f_{yyt}$ (matching `` on line 279) and $+\frac{1}{2}\frac{\gamma}{\beta}(f_{yy}^2 - f_y f_{3y})$, whereas `` prints $+\eta f_{yyt}$ and $+\frac{\gamma}{\beta}(f_{yy}^2 - f_y f_{3y})$. Differentiating `` at $\gamma = 0$ with respect to $x$ gives $+\alpha\beta[\frac{1}{2}(w_x w_{2x} - w w_{3x}) - (\eta w_{xt})_x]$, whereas `` prints $-\alpha\beta[\cdots]$.
   - **Formalization**: `Case2Boussinesq.lean` establishes `scaledDynamicRes_zeroST_case2_isBigO` and `partialX_case2Boussinesq2ExactRes_lift1D` for the exact residuals, and proves smooth counterexamples `r8c3_misprint_counterexample`, `r8c3_eta_yyt_sign_counterexample`, and `r8c3_1d_misprint_counterexample`.

6. **Section 4, Eq. `` (lines 282–285) — Sign of perturbative inversion correction**
   - **Note**: Multiplying `` ($\eta(1 - \alpha\beta f_{xxt} - \alpha\gamma f_{yyt}) = -\{f_t + \cdots\}$) by $(1 + \alpha\beta f_{xxt} + \alpha\gamma f_{yyt})$ yields $\eta = -\{f_t + \cdots\} - f_t(\alpha\beta f_{xxt} + \alpha\gamma f_{yyt}) + O(\beta^3)$, whereas `` prints $+f_t(\alpha\beta f_{xxt} + \alpha\gamma f_{yyt})$ outside $-\{\cdots\}$ (in addition to carrying over the omitted $\frac{1}{2}$ on $\frac{\gamma}{\beta}(f_{yy}^2 - f_y f_{3y})$).
   - **Formalization**: `Case2WaveEquation.lean` proves `case2Boussinesq2ExactRes_case2SurfaceFromFExact_isBigO` ($O(\beta^3)$) for `case2SurfaceFromFExact` and separates `case2SurfaceFromFPaper` via `r8c3eta_misprint_counterexample` on $f(x,y,t) = t(1+x^2)$.

7. **Section 4, Eq. `` (lines 291–365) — Misplaced scaling orders, bottom terms, and derivative typos in Case 2 single wave equation**
   - **Note**: In the printed single wave equation ``:
     - $-A G(f_{tt} f_{yyt} + f_t f_{2y2t}) - A(f_{tt} f_{2xt} + f_t f_{2x2t})$ appears at $O(1)$ outside $\beta^2[\cdots]$ (actually $O(\beta^2)$);
     - inside $\beta[\cdots]$: $-G A^2(\cdots)$ includes $+f_t f_x f_{x2yt} A^2$ and $+f_t f_{yy}$ along with $O(\beta^2)$ cubic terms, $-2 G A f_y f_{xy}$ prints $f_{xy}$ for $f_{yt}$, and $-2 f_x f_{xt}$ omits $A$;
     - inside $\beta^2[\cdots]$: $+A G^2 f_{xy} f_{3y}$ and $+A G f_{xy} f_{2xy}$ print $f_{xy}$ for $f_{yt}$, and the bottom terms print $D G (-h_h f_y - h f_{yy}) - D(h f_x + h f_{xx})$ instead of $-D(h_x f_x + h f_{xx}) - D G(h_y f_y + h f_{yy})$ (plus sign/factor discrepancies in the $A, A G, A G^2$ quadratic groups and $A^2$-level cubic products).
   - **Formalization**: `Case2WaveEquation.lean` derives the exact 47-term equation `case2WaveEqExactRes` to $O(\beta^3)$ (`case2Boussinesq1ExactRes_case2SurfaceFromFExact_isBigO`, `case2WaveEqExactRes_reconstruct_boussinesq_isBigO`, `case2WaveEqExactRes_reconstruct_euler_isBigO`), defines the verbatim printed `case2WaveEqPaperRes`, and proves `r7_8fin_misprint_counterexample` and `r7_8fin_bottom_misprint_counterexample`.

8. **Section 5, Eq. `` (line 397) — Sign and $D^2$ factor in Case 3 bottom expansion**
   - **Note**: Expanding `` at $z = \delta h = D\beta^2 h$ yields $F = \beta^3 D(h f_x)_x + \beta^4 D G (h f_y)_y + \frac{1}{2}\beta^5 D^2 (h^2 F_x)_x + O(\beta^6)$, whereas `` prints $-\beta^5 \frac{1}{2} D(h^2 F_x)_x$ (reversed sign and single factor $D$ instead of $D^2$; cf. $D^2$ in `` and ``).
   - **Formalization**: `Case3FifthOrderKdV.lean` proves `scaledBottomRes_potentialTrunc_seven_isBigO_case3` ($O(\beta^6)$) using `case3BottomF3` and refutes the $O(\beta^6)$ bound for both the verbatim printed term and the sign-corrected single-$D$ term via `r9c5_d_sq_counterexample`.

9. **Section 5, Eqs. `` (line 402), `` (line 412), `` (line 420), and `` (line 439) — Sign of $\frac{1}{120}\beta^2 f_{6x}$ (and $w_{5x}$)**
   - **Note**: As in Section 4, $-\frac{1}{\beta}\phi_z$ produces $+\frac{1}{120}\beta^2 f_{6x}$ in `` (and $+\frac{1}{120}\beta^2 w_{5x}$ in ``, ``), giving $-\beta^2(\frac{1}{24} f_{4x2t} - \frac{1}{120} f_{6x})$ in ``, whereas the printed equations carry $-\frac{1}{120}\beta^2 f_{6x}$ (`-\frac{1}{120}\beta^2 w_{5x}` and $-\beta^2(\frac{1}{24} f_{4x2t} + \frac{1}{120} f_{6x})$). (Also, lines 420 and 439 retain $f_x$ inside $-\delta(h f_x)_x$ after substituting $w = f_x$.)
   - **Formalization**: `Case3FifthOrderKdV.lean` proves the exact $O(\beta^3)$ derivations for `case3Boussinesq1Res` and `case3WaveEqRes` and separates the printed `case3Boussinesq1PaperRes` and `case3WaveEqPaperRes` via `r7c5_sixth_deriv_sign_counterexample` on $f(x,y,t) = x^6$.

10. **Section 6, Eq. `` (line 451) & line 453 — Bottom expansion typos in Case 4**
    - **Note**: Line 451 prints $G D^2 (h f_y)_y$ instead of $G D^2 (h^2 F_y)_y$ inside the $\alpha^6$ correction, and line 453 prints $F = \alpha^4(B D(h f_y)_y + D G(h f_y)_y)$ instead of $B D(h f_x)_x + D G(h f_y)_y$.
    - **Formalization**: `Case4Gardner.lean` establishes the exact $O(\alpha^8)$ expansion `scaledBottomRes_potentialTrunc_seven_isBigO_case4` and separates both printed lines via `r9c6_misprint_counterexample`.

11. **Section 6, inline line 484 & Eq. `` (lines 485–489) — Omitted $\alpha$, omitted $\frac{\gamma}{\beta}$, and $f_{xt}$ misprint**
    - **Note**: Line 484 omits the amplitude factor $\alpha$ in $\frac{1}{2}(f_x^2 + \frac{\gamma}{\beta} f_y^2)$ (cf. ``, line 462). In ``, the bottom term $-\delta[(h f_x)_x + (h f_y)_y]$ omits the factor $\frac{\gamma}{\beta}$ on $(h f_y)_y$, and the final cubic term inside $-\alpha^2[\cdots]$ prints $+4 f_x f_y f_{xt}$ instead of $+2\frac{\gamma}{\beta} f_x f_y f_{xy}$ (cross-product of $\alpha(f_x^2+\frac{\gamma}{\beta} f_y^2)/2$ in $\eta$ with $(f_x, f_y)$ in ``).
    - **Formalization**: `Case4Gardner.lean` proves `case4Boussinesq2Res_zeroST_case4SurfaceFromF` and `case4Boussinesq1Res_case4SurfaceFromF_isBigO` ($O(\alpha^3)$) for `case4SurfaceFromF` and `case4WaveEqExactRes`, and separates `case4WaveEqPaperRes` via `b12c6_misprint_counterexample` on $f(x,y,t) = xy$.

12. **Appendix B, Eqs. `` (lines 553–556) & `` (lines 566–568) — Omitted $\frac{1}{6}$ on $\gamma$-proportional dispersive terms**
    - **Note**: When substituting `f = f^{(0)} + \alpha a + \beta b + \gamma g + \delta d` (``) into `` (and `` along ``), the $O(\gamma)$ dispersive contribution is $-\frac{1}{6}\frac{\gamma}{\beta} f^{(0)}_{4y} + \frac{1}{2} f^{(0)}_{yytt} - \frac{1}{3} f^{(0)}_{xxyy}$ in ``, giving $\frac{1}{6}\frac{\gamma}{\beta} f^{(0)}_{4y} - \frac{1}{2} f^{(0)}_{yytt} + \frac{1}{3} f^{(0)}_{xxyy}$ on the right-hand side of ``, whereas `` prints $-\frac{\gamma}{\beta} f^{(0)}_{4y} - 2 f^{(0)}_{xxyy}$ and `` prints $\frac{\gamma}{\beta} f^{(0)}_{4y} + 2 f^{(0)}_{xxyy}$.
    - **Formalization**: `PerturbationHierarchy.lean` derives `case1WaveRawRes_appBPerturbedF_isBigO` and `case1WaveEqRes_appBPerturbedF_isBigO` ($O(\beta^2)$) for `appBLinearizedExactRes` / `appBGammaExactRes`, and `r23a_rg_misprint_counterexample` proves on the smooth homogeneous wave solution $f^{(0)}(x,y,t) = y^4 + 6 G y^2 t^2 + G^2 t^4$ that exact global solutions to printed ``–`` fail to solve `` or `` to $O(\beta^2)$ whenever $G \ne 0$.

## Source & Attribution

- **Title**: *Boussinesq's equations for (2+1)-dimensional gravity-surface waves in an ideal fluid model*
- **Author(s)**: Anna Karczewska, Piotr Rozmej
- **Copyright**: Copyright © 2021 Anna Karczewska, Piotr Rozmej (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.11150 (`arXiv:2108.11150v3`); DOI: https://doi.org/10.1007/s11071-022-07385-8; Nonlinear Dynamics Vol. 108 4069-4080 (2022) (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Formalized from `main.tex` (`arXiv:2108.11150v3`).
- **Scope**: Formalizes all compiled mathematical models, perturbative velocity-potential expansions, asymptotic `(2+1)`-dimensional Boussinesq derivations, `(1+1)`-dimensional KdV-type and Gardner reductions, single auxiliary-potential wave equations, Appendix A surface-tension asymptotics, and Appendix B linearized wave-equation hierarchy in Sections 2–6 and Appendices A–B. In Sections 4–6, prose comparisons asserting exact equivalence with single `(1+1)`-dimensional PDEs in earlier papers (`KRcnsns`, `BS2013`, `MS90`) are captured at the level of the compiled `(1+1)`-dimensional Boussinesq systems derived directly in the source text (``–``, ``–``, ``–``), alongside the Section 3 generalized KdV derivation (``).
- **Carriers**: Smooth multivariable scalar fields (`IsSmooth1`–`IsSmooth4`) bridged to `TauCeti.PDE.partialDeriv` and `EuclideanSpace ℝ (Fin d)` via `PaperLib.Analysis.PDE.Biharmonic`, with right-neighborhood `Filter` asymptotics (`Asymptotics.IsBigO` along `𝓝[>] (0 : ℝ)`).

## Module Map

| Module | Source Coverage | Key Contents |
|:--- |:--- |:--- |
| [`SmoothCalculus.lean`](Papers/arxiv_2108_11150/SmoothCalculus.lean) | Preliminaries (§2–§6) | `IsSmooth1`–`IsSmooth4`, `EuclideanSpace` `TauCeti.PDE.partialDeriv` bridges, Schwarz symmetry (`deriv3_comm_deriv3`), coordinate lifts, `IsBigO` order-separation lemmas |
| [`EulerScaling.lean`](Papers/arxiv_2108_11150/EulerScaling.lean) | §2 (``–``), §5.1 (``), App. A | Dimensional/dimensionless Euler equations, exact mean-curvature surface tension (`dimMeanCurvatureDiv`), scaling equivalences, capillary asymptotics |
| [`VelocityPotential.lean`](Papers/arxiv_2108_11150/VelocityPotential.lean) | §2 (``–``) | Horizontal Laplacian `horizLap`, Laplace power-series recursion `laplaceCoeff`, truncated potentials `potentialTrunc`, `O(ε^k)` Laplace remainders |
| [`Case1KdV.lean`](Papers/arxiv_2108_11150/Case1KdV.lean) | §3 (``) | Case 1 (`α, γ, δ = O(β)`): bottom expansion, first-order `(2+1)`D Boussinesq, `(1+1)`D KdV reduction (``), single wave equation (``) |
| [`Case2Boussinesq.lean`](Papers/arxiv_2108_11150/Case2Boussinesq.lean) | §4 (``, ``, ``, ``, ``) | Case 2 (`α, γ = O(β), δ = O(β^2)`): second-order `(2+1)`D Boussinesq system, `(1+1)`D extended KdV system, exact vs printed counterexamples |
| [`Case2WaveEquation.lean`](Papers/arxiv_2108_11150/Case2WaveEquation.lean) | §4 (``, ``, ``) | Asymptotic inversion for `η`, elimination yielding the 47-term second-order wave equation `case2WaveEqExactRes`, converse Euler reconstruction |
| [`Case3FifthOrderKdV.lean`](Papers/arxiv_2108_11150/Case3FifthOrderKdV.lean) | §5 (``), §5.1 (Case 5a) | Case 3 (`α, γ, δ = O(β^2)`): second-order Boussinesq (`τ = 0` & `τ ≠ 0`), wave equation (``), `(1+1)`D fifth-order KdV Boussinesq |
| [`Case4Gardner.lean`](Papers/arxiv_2108_11150/Case4Gardner.lean) | §6 (``) | Case 4 (`β, γ, δ = O(α^2)`): second-order Boussinesq (`τ ≠ 0`), wave equation for `τ = 0` (``), `(1+1)`D Gardner Boussinesq |
| [`PerturbationHierarchy.lean`](Papers/arxiv_2108_11150/PerturbationHierarchy.lean) | App. B (``) | First-order hierarchy (``–``), parameter-arbitrariness decoupling, `` reconstruction, smooth 2D uneven-bottom witness |
| [`../arxiv-2108.11150.lean`](Papers/arxiv_2108_11150/) | Root export | Public umbrella module re-exporting all nine components |

## Notes

Printed sign, scaling-factor, and typographical discrepancies identified during formalization of `arXiv:2108.11150v3`—each backed by a verified smooth counterexample and repaired derivation—are detailed in [Formalization Notes](#formalization-notes).
