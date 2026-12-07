# Neuron Growth Control by PDE Backstepping: Axon Length Regulation by Tubulin Flux Actuation in Soma (`arXiv:2109.14095v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cenk Demir, Shumon Koga, and Miroslav Krstic, *"Neuron Growth Control by PDE Backstepping: Axon Length Regulation by Tubulin Flux Actuation in Soma"*, `arXiv:2109.14095v1` (`2021-09-28`).

## Formalization Notes

Source: Cenk Demir, Shumon Koga, and Miroslav Krstic, *"Neuron Growth Control by PDE Backstepping: Axon Length Regulation by Tubulin Flux Actuation in Soma"*, `arXiv:2109.14095v1` (`2021-09-28`, `final_CDC_draft.tex`).

All main results of `arXiv:2109.14095v1`—exact Volterra invertibility of the moving-boundary backstepping transformation, Lemma 1 (`\eqref{vdotbound}`), Lemma 2, Lemma 3 (`\eqref{V-decay}`), and Theorem 1—hold under standard Lean axioms once the following sign and constant discrepancies in intermediate displayed equations and Table I are accounted for. Each item below is accompanied by a compiling Lean 4 counterexample on physical `AxonParameters` carriers.

---

### 1. Sign of Moving-Boundary Forcing Term in Target PDE `\eqref{tar-PDE}`

- **Compiled location**: Section 3.1, `\eqref{tar-PDE}` (`final_CDC_draft.tex`, lines 349–350; see also Section 4.3, `\eqref{A-3-2:V2dot2-1}`, line 608).
- **Printed expression**:
  $$w_t(x, t) = D w_{xx}(x, t) - a w_x(x, t) - g w(x, t) - \dot{l}(t) F(x, X(t)),$$
  with $F(x, X(t)) = (\phi'(x - l(t))^\top - k(x, l(t)) C^\top) X(t)$ (`\eqref{F-def}`, line 366).
- **Discrepancy and consistent repair**: Differentiating $w(x, t) = u(x, t) - \int_x^{l(t)} k(x, y) u(y, t)\, dy - \phi(x - l(t))^\top X(t)$ (`\eqref{bkst}`) with respect to $t$ yields $-\dot{l}(t) k(x, l(t)) u(l(t), t) + \dot{l}(t) \phi'(x - l(t))^\top X(t) = +\dot{l}(t) F(x, X(t))$ rather than $-\dot{l}(t) F(x, X(t))$. Notably, the Lyapunov analysis in Section 4.3 already uses the consistent $+\dot{l}(t) F(x, X(t))$ sign in `\eqref{V1dot-2}` (line 604), `\eqref{A-3-2:V2dot2-4}` (lines 614–615), and `\eqref{dotVwalpha}` (lines 646–647).
- **Counterexample and formalization**: `errata_target_pde_minus_sign_mismatch` (`MainTheorems.lean`) verifies on `unitAxonParams` with Hurwitz gain `K = ![0, 1]` that the PDE with $-\dot{l}(t) F(x, X(t))$ fails at $(l(0), 0)$, while `IsTargetSystemSol` (`TargetSystem.lean`) and `backsteppingTransform_pde` (`Backstepping.lean`) establish exact target-PDE matching with $+\dot{l}(t) F(x, X(t))$.

---

### 2. Sign of $B C^\top$ in Forward Gain-Kernel ODE `\eqref{phiODE1}`–`\eqref{phix}`

- **Compiled location**: Section 3.2, `\eqref{phiODE1}` (lines 412–413), `\eqref{phiup1}` (line 424), and `\eqref{phix}` (line 438).
- **Printed expression**: Line 438 defines
  $$N_1 = \begin{bmatrix} 0 & \frac{1}{D}\left(g I + A + \frac{a}{D} B C^\top\right) \\ I & \frac{1}{D}(B C^\top + a I) \end{bmatrix}.$$
- **Discrepancy and consistent repair**: Integrating $-\int_x^{l(t)} k(x, y) D u_{yy}(y, t)\, dy$ twice by parts produces $+D k_y(x, l(t)) u(l(t), t) = +\phi'(x - l(t))^\top B C^\top X(t)$ rather than $-D k_y(x, l(t)) C^\top X(t)$ in `\eqref{phiODE1}`, so the ODE for $\phi$ is
  $$D \phi''(s)^\top + \phi'(s)^\top (B C^\top - a I) - \phi(s)^\top \left(g I + A + \frac{a}{D} B C^\top\right) = 0,$$
  corresponding to lower-right block $\frac{1}{D}(a I - B C^\top)$ (`matN1` in `Kernels.lean`). (In addition, `\eqref{phiODE3}` on line 414 omits a transpose on $\phi'(0)^\top = k(l(t), l(t)) C^\top + K^\top$, as corrected immediately in `\eqref{phiup3}` on line 425.)
- **Counterexample and formalization**: `errata_matN1Paper_ode_mismatch` (`SublevelBounds.lean`) shows on `unitAxonParams` with `K = ![0, 1]` that `phiPaper` (defined via the printed matrix `matN1Paper`) has nonzero PDE-matching ODE residual `-2` at `s = 0`, whereas `phiKernel_ode` (`Kernels.lean`) and `backsteppingTransform_pde` (`Backstepping.lean`) hold identically for `matN1`.

---

### 3. Signs in Inverse Gain-Kernel ODE `\eqref{eqn:inv-ker-1}`–`\eqref{eqn:inv-ker-6}`

- **Compiled location**: Section 3.2, lines 450 and 452–453.
- **Printed expression**: Line 450 prints $q_x(x, x) + q_y(y, y) = 0$ (index typo for $q_x(x, x) + q_y(x, x) = 0$), and lines 452–453 print
  $$D \varphi''(x - l(t))^\top + a \varphi'(x - l(t))^\top + (g I + A + B K^\top) \varphi(x - l(t))^\top = 0.$$
- **Discrepancy and consistent repair**: Differentiating the Volterra resolvent relation $\varphi(s)^\top = \phi(s)^\top - \frac{1}{D} \int_s^0 (\varphi(s - r)^\top B) \phi(r)^\top\, dr$ twice yields
  $$D \varphi''(s)^\top - a \varphi'(s)^\top - \varphi(s)^\top (g I + A + B K^\top) = 0,$$
  with right-multiplication of the row vector $\varphi(s)^\top$ by $(g I + A + B K^\top)$ and minus signs on both lower-order terms (`matN2` in `Kernels.lean`).
- **Counterexample and formalization**: `errata_invPhiKernel_negated_ode_mismatch` (`MainTheorems.lean`) shows on `unitAxonParams` with `K = ![0, 1]` that the exact Volterra inverse kernel `invPhiKernel` (verified to invert `\eqref{bkst}` in `Volterra.lean`) has nonzero residual under the `+` signs at `s = 0`, while satisfying `invPhiKernel_ode` (`Kernels.lean`).

---

### 4. Coupling Weight $d_2$ Upper Bound in Proof of Lemma 1

- **Compiled location**: Section 4.3, proof of Lemma 1, line 626.
- **Printed expression**:
  $$d_2 \le \min\left\{\frac{D \lambda_{\min}(Q)}{64 \bar{l} |B^\top P|^2},\; \frac{g D \lambda_{\min}(Q)}{16 a |B^\top P|^2}\right\}.$$
- **Discrepancy and consistent repair**: To absorb the boundary term $d_2 \frac{4 \gamma^2 |B^\top P|^2}{\lambda_{\min}(Q)} w(0, t)^2$ from `\eqref{dotV3last}` into $\frac{\gamma g}{4} w(0, t)^2$ from `\eqref{A-3-2:V2dot2-4}`, one needs $d_2 \le \frac{g \lambda_{\min}(Q)}{16 \gamma |B^\top P|^2}$ (inversely proportional to $\gamma$, which may be chosen arbitrarily large subject to $\gamma \ge a / D$, rather than $a / D$). Because Lemma 1 states existentially that `\eqref{vdotbound}` holds *"for sufficiently large $d_1 > 0$ and small $d_2 > 0$"*, the theorem statement of Lemma 1 itself holds verbatim (choosing $d_2$ small enough also ensures $\alpha \le d_2(2 d_1 D + g)/4 \le 2 g + D / (4 \bar{l}^2)$, reconciling the printed $\bar{l}$ in line 597 with $\bar{l}^2$ in `\eqref{poincare-1}`).
- **Counterexample and formalization**: `errata_lemma1_d2_formula_unit_witness` (`SublevelBounds.lean`) exhibits physical parameters (`unitAxonParams`, $P = \mathtt{lyapunovMatrixP}$, $Q = I$, $\gamma = 2 a / D$) where $d_2 = \frac{g D \lambda_{\min}(Q)}{16 a |B^\top P|^2}$ violates $d_2 \frac{4 \gamma^2 |B^\top P|^2}{\lambda_{\min}(Q)} \le \frac{\gamma g}{4}$, and `lyapunov_vdot_bound_lemma1` (`Lyapunov.lean`) proves Lemma 1 with the $\gamma$-dependent threshold.

---

### 5. Sublevel Threshold $M_1$ Formula in Proof of Lemma 2

- **Compiled location**: Section 4.4, proof of Lemma 2, line 741.
- **Printed expression**: Line 741 writes $|X|^2 \le \frac{1}{\lambda_{\min}(P)} X^\top P X \le \frac{d_2}{\lambda_{\min}(P)} V$ and sets $M_1 = \frac{\lambda_{\min}(P)}{d_2} r^2$.
- **Discrepancy and consistent repair**: Since $d_2 X^\top P X = d_2 V_3 \le V$ (`\eqref{Vtotal}`), one has $X^\top P X \le \frac{1}{d_2} V$ and $|X|^2 \le \frac{1}{d_2 \lambda_{\min}(P)} V$, so the valid threshold is $M_1 = d_2 \lambda_{\min}(P) r^2$. Because Lemma 2 asserts existentially *"There exists a positive constant $M_1 > 0$..."*, the statement of Lemma 2 holds verbatim.
- **Counterexample and formalization**: `errata_lemma2_M1_formula_counterexample` (`SublevelBounds.lean`) shows for $P = I$, $d_2 = 1/4$, $r = 1$, and $X = [1, 0]^\top$ that $d_2 X^\top P X = 1/4 < (\lambda_{\min}(P)/d_2) r^2 = 4$ while $|X|^2 = 1 \not< r^2$, and `lyapunov_sublevel_bounds` (`SublevelBounds.lean`) proves Lemma 2 with $M_1 = d_2 \lambda_{\min}(P) r^2$.

---

### 6. Feedback Gain $k_1$ Sign in Table I (``)

- **Compiled location**: Section 5, Table I (``, line 784).
- **Printed expression**: Table I lists $k_1 = -0.1$ alongside $D = 10^{-5}$, $a = 10^{-8}$, $g = 5 \times 10^{-7}$, $l_{\mathrm{c}} = 4 \times 10^{-6}$, $r_{\mathrm{g}} = 1.783 \times 10^{-5}$, $c_\infty = 0.0119$, $\tilde{r}_{\mathrm{g}} = 0.053$, and $k_2 = 10^{13}$.
- **Discrepancy and consistent repair**: For Table I's biological constants, $\beta = D / l_{\mathrm{c}} = 2.5$, $\tilde{a} = -0.10354475$, and $\tilde{a} / \beta = -0.0414179$, so $k_1 = -0.1 < \tilde{a} / \beta$ violates the Routh–Hurwitz condition $k_1 > \tilde{a} / \beta$ (`\eqref{K-def}`, line 357) and gives $\mathrm{tr}(A + B K^\top) = \tilde{a} - \beta k_1 > 0$. Changing the sign to $k_1 = +0.1$ (or any $k_1 > -0.0414179$) makes $A + B K^\top$ Hurwitz stable.
- **Counterexample and formalization**: `errata_tableOne_k1_lt_threshold` and `errata_tableOne_k1_not_hurwitz` (`SublevelBounds.lean`) prove that $K = [-0.1, 10^{13}]$ is not Hurwitz on `tableOneParams`, while `tableOneParams_closedLoop_nonvacuous` (`MainTheorems.lean`) verifies that $K = [0.1, 10^{13}]$ with $\gamma = 10^4$ satisfies all hypotheses of Theorem 1.

## Source & Attribution

- **Title**: *Neuron Growth Control by PDE Backstepping: Axon Length Regulation by Tubulin Flux Actuation in Soma*
- **Author(s)**: Cenk Demir, Shumon Koga, Miroslav Krstic
- **Copyright**: Copyright © 2021 Cenk Demir, Shumon Koga, Miroslav Krstic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.14095 (`arXiv:2109.14095v1`, submitted `2021-09-28`); arXiv `math.OC` (2021).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated into Lean 4, with sign and constant discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, and theorems in `Papers.arxiv_2109_14095` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars or conditional conjecture hypotheses.

- **Formalized mathematical content (Sections 2–5)**:
  - **Section 2 (`Model.lean`)**: Nonlinear moving-boundary reaction–advection–diffusion PDE and growth-cone ODEs (`\eqref{sys1}`–`\eqref{sys5}`), exact steady-state concentration profile $c_{\mathrm{eq}}(x)$ and soma flux $q_{\mathrm{s}}^*$ (`\eqref{ceq}`), reference-error coordinates (`\eqref{xdef}`), linearized reference-error plant (`\eqref{ulin-PDE}`–`\eqref{C-def}`), spatial $H_1$-norm squared $Z(t)$ (`h1ErrorNormSq`), and the biological parameter benchmark from Table I (`tableOneParams`).
  - **Section 3 (`Kernels.lean`, `Volterra.lean`, `TargetSystem.lean`, `Backstepping.lean`)**: Routh–Hurwitz criterion for $A + B K^\top$ (`\eqref{K-def}`), continuous Lyapunov equation solution $P$, forward and inverse Volterra/ODE gain kernels $(k, \phi)$ and $(q, \varphi)$ (`\eqref{kernel1}`–`\eqref{phix}`, `\eqref{eqn:inv-ker-1}`–`\eqref{eqn:inv-ker-6}`), exact Volterra resolvent identities and $H^1$ spatial invertibility of `\eqref{bkst}`, soma boundary feedback law $U(t)$ (`\eqref{real-input}`), $C^{2,1}$ regularity of $w(x, t)$ on the moving domain $\{0 \le x \le l(t)\}$, and exact mapping of classical closed-loop solutions onto the nonlinear target PDE–ODE system (`\eqref{tar-PDE}`–`\eqref{tar-ODE}`).
  - **Section 4 (`PoincareAgmon.lean`, `Lyapunov.lean`, `SublevelBounds.lean`, `MainTheorems.lean`)**: Moving-domain Poincaré and Agmon inequalities (`\eqref{poincare-1}`, `\eqref{Agmon}`), moving-boundary Reynolds transport and exact time derivatives of $V_1$, $V_2 + \frac{\gamma}{2} w(0, t)^2$, and $V_3$ (`\eqref{V1dot-2}`–`\eqref{V3dot}`), Lemma 1 (`lyapunov_vdot_bound_lemma1`, `\eqref{vdotbound}`), Lemma 2 (`lyapunov_sublevel_bounds`), Lemma 3 (`lyapunov_exp_decay_lemma3`, `\eqref{V-decay}`), uniform $H_1$ norm equivalence between $Z(t)$ and $V(t)$, and Theorem 1 (`local_exponential_stability`).
- **Non-theorem boundary (Section 5 plots)**: Numerical trajectory plots (`Fig. 2`) are empirical simulation illustrations rather than mathematical claims; the biological parameter table (`Table I`, ``) is formalized as `tableOneParams`, with its gain sign note recorded in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2109_14095/Model.lean` | `AxonParameters`, `IsPhysical`, `tableOneParams`, `unitAxonParams`, `steadyStateConc`, `steadyStateFlux`, `isNonlinearAxonSol_steadyState`, `IsLinearizedErrorSol`, `h1ErrorNormSq`, `exists_nontrivial_isLinearizedErrorSol` |
| `Papers/arxiv_2109_14095/PoincareAgmon.lean` | `poincare_dirichlet_right_bound`, `poincare_robin_deriv`, `agmon_robin_endpoint`, `sq_intervalIntegral_mul_le_of_continuousOn` |
| `Papers/arxiv_2109_14095/Kernels.lean` | `closedLoopMatA`, `isHurwitzStable_closedLoopMatA_iff`, `lyapunovMatrixP`, `matN1`, `matN1Paper`, `phiKernel`, `backsteppingKernel`, `matN2`, `invPhiKernel`, `invBacksteppingKernel`, `targetForcingVec`, `exists_kernel_bounds`, `exists_targetForcing_bounds` |
| `Papers/arxiv_2109_14095/Volterra.lean` | `invPhiKernel_eq_phiKernel_add_integral`, `invBacksteppingKernel_resolvent`, `volterra_spatial_inversion`, `volterra_spatial_deriv_inversion` |
| `Papers/arxiv_2109_14095/TargetSystem.lean` | `feedbackKernelVec`, `realControlLaw`, `IsClosedLoopSol`, `IsTargetSystemSol`, `lyapunovV1`, `lyapunovV2`, `lyapunovV3`, `lyapunovTotal` |
| `Papers/arxiv_2109_14095/Backstepping.lean` | `backsteppingTransform`, `backsteppingTransformX`, `backsteppingTransformXX`, `backsteppingTransformT`, `backsteppingTransformXT`, `isClassicalAxonFieldOn_backsteppingTransform`, `isTargetSystemSol_of_isClosedLoopSol` |
| `Papers/arxiv_2109_14095/Lyapunov.lean` | `hasDerivWithinAt_lyapunovV1`, `hasDerivWithinAt_lyapunovV2`, `hasDerivWithinAt_lyapunovV2_add_left`, `hasDerivWithinAt_lyapunovV3`, `hasDerivWithinAt_lyapunovTotal`, `lemmaOneAlpha`, `lyapunov_vdot_bound_pointwise`, `lyapunov_vdot_bound_lemma1` |
| `Papers/arxiv_2109_14095/SublevelBounds.lean` | `exp_decay_of_hasDerivWithinAt_le`, `exp_decay_of_sublevel_riccati`, `lyapunov_sublevel_bounds`, `lyapunov_sublevel_bounds_of_target`, and formal counterexample witnesses |
| `Papers/arxiv_2109_14095/MainTheorems.lean` | `exists_lyapunovTotal_le_mul_h1ErrorNormSq`, `exists_h1ErrorNormSq_le_mul_lyapunovTotal`, `lyapunov_exp_decay_lemma3`, `local_exponential_stability_of_hurwitz`, `local_exponential_stability`, and biological benchmark checks |

See `## Formalization Notes` for a summary of sign and constant discrepancies identified during formalization alongside their Lean counterexamples and amended statements.
