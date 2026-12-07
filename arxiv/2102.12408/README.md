# A deep neural network approach on solving the linear transport model under diffusive scaling (`arXiv:2102.12408v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, proven under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of the paper **A deep neural network approach on solving the linear transport model under diffusive scaling** by Liu Liu, Tieyong Zeng, and Zecheng Zhang.

## Formalization Notes

The notes below record statement refinements and typographic discrepancies in the source preprint `main_final.tex` (`arXiv:2102.12408v1`, *A deep neural network approach on solving the linear transport model under diffusive scaling*, Liu Liu, Tieyong Zeng, and Zecheng Zhang) together with their formalized formulations and compiling Lean 4 counterexamples on genuine carriers.

---

### 1. Incoming Phase-Boundary Domain in Continuous `Loss_BC` (Section 3.1, Eq. (3.3))

- **Source location**: `main_final.tex`, Section 3.1, Eq. (3.3), line 187 (compared with lines 182, 249, 275, 294, and 418).
- **Note**: On line 182, the inflow boundary condition is specified strictly on the incoming phase boundary $\gamma_- = \{(x, v) \in \partial\Omega \times [-1, 1] : n_x \cdot v < 0\}$, matching the Test II boundary data (line 418) and the authors' own convergence proof (lines 249, 275, and 294), where $\mathrm{Loss}_{\mathrm{BC}} = \lVert f_j - g \rVert_{L^2(\gamma_T^-)}^2$. However, Eq. (3.3) (line 187) displays the inner velocity integral over all $V = [-1, 1]$ rather than $\{v \in [-1, 1] : n_x \cdot v < 0\}$. For an exact solution $f$ of the inflow IBVP when $g$ is only prescribed on $\gamma_-$ (and vanishes on the outgoing boundary $\gamma_+$), the full-velocity integral includes a strictly positive outgoing residual.
- **Amended formalization & Lean counterexample**:
  - Amended definition and vanishing theorem: [`lossBC`](Papers/arxiv_2102_12408/TransportModel.lean#L586-L589) and [`lossTotal_eq_zero_of_isInflowTransportSol`](Papers/arxiv_2102_12408/TransportModel.lean#L649-L682) in `Papers.arxiv_2102_12408`.
  - Compiling Lean counterexample: [`inflowBoundaryLoss_fullVelocity_ne_zero`](Papers/arxiv_2102_12408/AsymptoticAndNumerical.lean#L1296-L1406), proving on the exact $C^\infty$ classical solution $f = \mathrm{polyTransportSol}\,(1/10)\,2$ (`IsInflowTransportSol`) that `lossBC 1 0 1 g f = 0`, whereas the full-velocity boundary integral over $v \in [-1, 1]$ is strictly positive (`≠ 0`).

---

### 2. Knudsen Scaling Factor and Velocity Quadrature Normalization in Discrete `Loss_GE` (Section 3.1, Eq. (3.1))

- **Source location**: `main_final.tex`, Section 3.1, Eq. (3.1), lines 159–160 and line 164 (compared with Eq. (2.1) on line 130 and the continuous integrand on line 157).
- **Note**:
  1. **Omitted Knudsen factor $\varepsilon$ on $\partial_t f^{nn}$ (line 159)**: While Eq. (2.1) (line 130) and the continuous residual (line 157) read $\varepsilon \partial_t f + v \partial_x f - \frac{1}{\varepsilon}\mathcal{L}(f)$, the discrete collocation formula on line 159 omits $\varepsilon$ before $\partial_t f^{nn}(t_i, x_j, v_k)$, leaving a residual discrepancy of $(1 - \varepsilon)\partial_t f$ whenever $\varepsilon \ne 1$ and $\partial_t f \ne 0$.
  2. **Quadrature normalization factor $\frac{1}{2 N_k}$ vs $\frac{1}{N_k}$ (line 164)**: On $V = [-1, 1]$ with Lebesgue measure $\lvert V \rvert = 2$, a uniform $N_k$-point rule has quadrature weights $w_{v,k} = \frac{2}{N_k}$, so the discrete collision operator approximating $\sigma(x)\bigl(\frac{1}{2}\int_{-1}^1 f\,dv - f\bigr)$ has average $\frac{1}{2}\sum_k \frac{2}{N_k} f_k = \frac{1}{N_k}\sum_k f_k$ rather than $\frac{1}{2 N_k}\sum_k f_k$. With $\frac{1}{2 N_k}$, the discrete collision operator fails to vanish on nonzero constant equilibrium distributions $f \equiv c \ne 0$.
- **Amended formalization & Lean counterexamples**:
  - Amended definitions and exactness lemma: [`discreteCollisionOp`](Papers/arxiv_2102_12408/AsymptoticAndNumerical.lean#L247-L249), [`discreteCollisionOp_const`](Papers/arxiv_2102_12408/AsymptoticAndNumerical.lean#L253-L258), and [`discreteLossGE`](Papers/arxiv_2102_12408/AsymptoticAndNumerical.lean#L262-L270).
  - Compiling Lean counterexamples: [`discreteLossGE_and_collisionOp_counterexamples`](Papers/arxiv_2102_12408/AsymptoticAndNumerical.lean#L1416-L1453), proving both that `discreteLossGE` vanishes on `polyTransportSol (1/10) 2` under Simpson quadrature (`w_v = ![1/3, 4/3, 1/3]`) while omitting $\varepsilon$ yields squared residual `(9/10)^2 ≠ 0`, and that `discreteCollisionOp` annihilates any constant distribution `c ≠ 0` while the $\frac{1}{2 N_k}$ factor yields `-(1/2) * σ x * c ≠ 0`.

---

### 3. Moving-Average Weight Update in Adaptive Weight Balancing (Appendix B, Algorithm 1)

- **Source location**: `main_final.tex`, Appendix B, Algorithm 1, line 547 (compared with line 542).
- **Note**: Line 542 computes the instantaneous balancing weight $\hat{\lambda}_i = \max_\theta \lvert \nabla_\theta \mathcal{L}_G(\theta_n) \rvert / \overline{\lvert \nabla_\theta \mathcal{L}_i(\theta_n) \rvert}$, and line 547 states the moving-average update as $\lambda_i = (1 - \alpha)\lambda_i + \alpha\lambda_i$, which simplifies algebraically to $\lambda_i$ for every $\alpha \in \mathbb{R}$ and discards $\hat{\lambda}_i$. The exponential moving average update uses $\hat{\lambda}_i$ in the second term: $\lambda_i = (1 - \alpha)\lambda_i + \alpha\hat{\lambda}_i$.
- **Amended formalization & Lean counterexamples**:
  - Amended definitions and invariants: [`emaWeightStep`](Papers/arxiv_2102_12408/AsymptoticAndNumerical.lean#L970-L971) and [`adaptiveWeightSeq`](Papers/arxiv_2102_12408/AsymptoticAndNumerical.lean#L975-L977), together with [`emaWeightStep_pos`](Papers/arxiv_2102_12408/AsymptoticAndNumerical.lean#L1007-L1015), [`emaWeightStep_mem_Icc`](Papers/arxiv_2102_12408/AsymptoticAndNumerical.lean#L1019-L1023), and [`adaptiveWeightSeq_pos`](Papers/arxiv_2102_12408/AsymptoticAndNumerical.lean#L1027-L1032).
  - Compiling Lean counterexample: [`emaWeightStep_self_update_ne`](Papers/arxiv_2102_12408/AsymptoticAndNumerical.lean#L1464-L1480), showing that for the paper's parameter $\alpha = 9/10$, initial weight $\lambda = 1$, and gradients `gGE = ![2]`, `gLi = ![1]` (yielding $\hat{\lambda} = 2$), $(1 - \alpha)\lambda + \alpha\lambda = 1$ whereas `emaWeightStep α lam lamHat = 19/10 ≠ 1`.

---

### 4. Explicit Hypotheses, Weight Prefactor, and Scope in Theorem 4.2 (Section 4.2, Eqs. (4.6)–(4.8))

- **Source location**: `main_final.tex`, Section 4.2, Theorem 4.2 and Eqs. (4.6)–(4.8), lines 262–306 (and abstract / Sections 1 and 6 prose).
- **Note**:
  1. **Omitted Knudsen factor $\varepsilon$ in Eq. (4.6) (line 272)**: While the energy identity Eq. (4.7) (line 283) includes $\varepsilon \partial_t (f - f_j)^2$, Eq. (4.6) writes $[\partial_t + v \cdot \nabla_x]\{f - f_j\}$ without the factor $\varepsilon$ on $\partial_t$. The formalization uses the full diffusive-scaling transport residual $[\varepsilon \partial_t + v \cdot \nabla_x](f - f_j) = d_{ge,j} + \frac{1}{\varepsilon}\mathcal{L}(f - f_j)$, consistent with Eq. (2.1) and Eq. (4.7).
  2. **Explicit positive loss weights and repaired Grönwall prefactor (line 299)**: For $\mathrm{Loss}_{\mathrm{Total}} = w_g \mathrm{Loss}_{\mathrm{GE}} + w_i \mathrm{Loss}_{\mathrm{IC}} + w_b \mathrm{Loss}_{\mathrm{BC}} \to 0$ to control each individual loss term, the formalization requires strictly positive weights $0 < w_g, w_i, w_b$ (together with $0 < \varepsilon$). Furthermore, line 299 bounds $\mathrm{Loss}_{\mathrm{IC}} + \frac{1}{\varepsilon}\mathrm{Loss}_{\mathrm{BC}} + \frac{1}{\varepsilon}\mathrm{Loss}_{\mathrm{GE}}$ by $\frac{1}{\varepsilon}\mathrm{Loss}_{\mathrm{Total}}$, which implicitly assumes unit weights and $\varepsilon \le 1$; for arbitrary positive weights and any $\varepsilon > 0$ (including $\varepsilon > 1$), the formalization uses the exact prefactor $\max\bigl(\frac{1}{w_i}, \max\bigl(\frac{1}{\varepsilon w_b}, \frac{1}{\varepsilon w_g}\bigr)\bigr)$.
  3. **Inflow boundary condition scope (lines 276 and 283)**: Although line 276 briefly mentions $d_{bc,j}$ for specular reflection, the energy identity Eq. (4.7) and the Grönwall estimate that follows are formulated specifically for the inflow boundary condition on $\gamma_T^-$. Our Theorem 4.2 formalization matches Eq. (4.7) in scoping to inflow boundary conditions, and directly bounds the $L^\infty([0, T]; L^2)$ error in terms of $\mathrm{Loss}_{\mathrm{Total}}$ without requiring Theorem 4.1's auxiliary approximation parameter $\eta_j$.
  4. **Convergence topology**: While the abstract and Sections 1 and 6 informally refer to "pointwise" convergence, Theorem 4.2 proves convergence in $L^\infty([0, T]; L^2([a, b] \times [-1, 1]))$ (and hence pointwise in $t \in [0, T]$ in $L^2([a, b] \times [-1, 1])$), which is what is formalized.
- **Formalization**:
  - [`mul_deriv_l2ErrorSq_le`](Papers/arxiv_2102_12408/SolutionConvergence.lean#L869), [`l2ErrorSq_le_gronwall`](Papers/arxiv_2102_12408/SolutionConvergence.lean#L1155), [`linfL2Error_le_of_lossTotal`](Papers/arxiv_2102_12408/SolutionConvergence.lean#L1191), [`tendsto_linfL2Error_zero_of_tendsto_lossTotal`](Papers/arxiv_2102_12408/SolutionConvergence.lean#L1266), and [`tendsto_l2Error_zero_of_tendsto_lossTotal`](Papers/arxiv_2102_12408/SolutionConvergence.lean#L1298) in `Papers.arxiv_2102_12408`.

## Source & Attribution

- **Title**: *A deep neural network approach on solving the linear transport model under diffusive scaling*
- **Author(s)**: Liu Liu, Tieyong Zeng, Zecheng Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2102.12408v1 (`arXiv:2102.12408v1`); arXiv math.NA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical results, governing equations, loss functionals, benchmark definitions, and asymptotic derivations from `main_final.tex`:

- **Section 2 — Diffusive-Scaling Linear Transport Model**: 1D spacetime-velocity box $[0, T] \times [a, b] \times [-1, 1]$, partial derivatives $\partial_t f$ and $\partial_x f$ on $C^1([0, T] \times [a, b] \times [-1, 1])$, linear scattering collision operator $\mathcal{L}(f)(x, v) = \sigma(x)\bigl(\frac{1}{2}\int_{-1}^1 f(w)\,dw - f(v)\bigr)$, exact $L^2_v([-1, 1])$ identity, $L^2_v$ contraction bound, and $L^2_v$ dissipativity.
- **Section 3 — Neural Network Formulation and PINN Loss Functionals**: single-hidden-layer neural networks on $\mathbb{R}^3$, phase boundary decomposition $\partial\Omega \times [-1, 1] = \gamma_+ \cup \gamma_- \cup \gamma_0$, and continuous as well as discrete quadrature governing equation ($\mathrm{Loss}_{\mathrm{GE}}$), initial condition ($\mathrm{Loss}_{\mathrm{IC}}$), inflow/specular boundary ($\mathrm{Loss}_{\mathrm{BC}}$), and total weighted ($\mathrm{Loss}_{\mathrm{Total}}$) PINN losses.
- **Section 4.1 — Convergence of the Total Loss Functional (Theorem 4.1)**: compact $C^1([0, T] \times [a, b] \times [-1, 1])$ universal approximation by single-hidden-layer $\tanh$ (and general bounded non-constant $C^1$) neural networks, explicit $O(\eta^2)$ bounds for $\mathrm{Loss}_{\mathrm{IC}}$, $\mathrm{Loss}_{\mathrm{BC}}$, $\mathrm{Loss}_{\mathrm{GE}}$, and convergence $\mathrm{Loss}_{\mathrm{Total}}(f_j) \to 0$ as $j \to \infty$ (with rate $O(j^{-2})$).
- **Section 4.2 — Convergence of the Neural Network Solution (Theorem 4.2)**: time differentiation of the instantaneous $L^2([a, b] \times [-1, 1])$ error under the integral sign, spatial integration by parts over $[a, b]$, inflow boundary flux estimates, energy differential inequality with Grönwall exponential stability bound, and convergence $\lVert f_j - f \rVert_{L^\infty([0, T]; L^2([a, b] \times [-1, 1]))} \to 0$ as $\mathrm{Loss}_{\mathrm{Total}}(f_j) \to 0$.
- **Section 5 & Appendices A–B — Benchmarks, Diffusive Relaxation System, Diffusion Limit, Adaptive Weights, and Classical Solution Witness**: uniform grids, relative $\ell^2$ density error, Test I double-peak Maxwellian initial data (positivity, evenness in $v$, 1-periodicity in $x$, $C^\infty$ smoothness), Test II inflow boundary layer data, bidirectional equivalence between the linear transport PDE and the $(r, j)$ diffusive relaxation system, macroscopic mass conservation, rigorous $\varepsilon \to 0^+$ asymptotic derivation of Fick's law $j_0 = -(v/\sigma)\partial_x\rho_0$ and the limiting diffusion equation $\partial_t\rho_0 = \partial_x\bigl(\frac{1}{3\sigma}\partial_x\rho_0\bigr)$, exponential moving average adaptive weight updates, and an explicit non-degenerate $C^\infty$ polynomial transport solution witness (`polyTransportSol`) verifying joint satisfiability of the main theorems.

*(Empirical stochastic gradient training runs, finite-difference reference solver execution, and plots in Section 5 are represented via their exact loss functionals, discrete grid definitions, and benchmark data rather than numerical experiments.)*

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2102_12408.TransportModel`](Papers/arxiv_2102_12408/TransportModel.lean) | Spacetime-velocity `C^1` calculus, collision operator $L^2$ properties, phase boundary partition, PDE/IBVP predicates, and continuous PINN loss functionals |
| [`Papers.arxiv_2102_12408.LossConvergence`](Papers/arxiv_2102_12408/LossConvergence.lean) | Single-hidden-layer ANN bridge (`annRealize3`, `ofShallowParams3`), compact $C^1$ universal approximation, $O(\eta^2)$ loss bounds, and Theorem 4.1 |
| [`Papers.arxiv_2102_12408.SolutionConvergence`](Papers/arxiv_2102_12408/SolutionConvergence.lean) | $L^\infty([0, T]; L^2)$ norm, parametric integral calculus, spatial integration by parts, Grönwall energy estimate, and Theorem 4.2 |
| [`Papers.arxiv_2102_12408.AsymptoticAndNumerical`](Papers/arxiv_2102_12408/AsymptoticAndNumerical.lean) | Coupled Theorems 4.1–4.2, Section 5 discrete losses & benchmarks (Tests I & II), Appendix A parity equivalence & $\varepsilon \to 0^+$ diffusion limit, Appendix B adaptive weights, and non-degenerate witness `polyTransportSol` |
| [`Papers.arxiv_2102_12408`](Papers/arxiv_2102_12408/) | Root module re-exporting all submodules |

## Key Formalized Results

| Paper Reference | Formalization |
|:--- |:--- |
| Eq. (2.1) | `IsTransportPDE`, `HasInitialCond`, `HasInflowBC`, `HasSpecularBC`, `HasPeriodicBC`, `IsInflowTransportSol` |
| Collision $L^2_v$ identity & bound (Eq. (4.3)) | `integral_collisionOp_sq_eq`, `integral_collisionOp_sq_le`, `integral_collisionOp_mul_eq`, `integral_collisionOp_mul_nonpos` |
| Phase boundary $\gamma = \gamma_+ \cup \gamma_- \cup \gamma_0$ | `outwardNormal`, `gammaPlus`, `gammaMinus`, `gammaZero`, `gamma_partition` |
| Eqs. (3.1)–(3.4) | `lossGE`, `lossIC`, `lossBC`, `lossBCSpecular`, `lossTotal`, `lossTotalSpecular` |
| Universal approximation on $K$ (Section 4) | `exists_ann_c1_approx_box`, `exists_ann_tanh_c1_approx_box`, `exists_ann_sigmoid_c1_approx_box` |
| **Theorem 4.1** | `lossIC_le_of_c1_bound`, `lossBC_le_of_c1_bound`, `lossGE_le_of_c1_bound`, `tendsto_lossTotal_zero`, `exists_ann_tanh_seq_tendsto_lossTotal` |
| Energy identity & Grönwall bound (Eqs. (4.6)–(4.8)) | `hasDerivAt_l2ErrorSq`, `integral_two_mul_dx_eq`, `neg_integral_vel_boundary_flux_le`, `mul_deriv_l2ErrorSq_le`, `l2ErrorSq_le_gronwall` |
| **Theorem 4.2** | `linfL2Error_le_of_lossTotal`, `tendsto_linfL2Error_zero_of_tendsto_lossTotal`, `tendsto_l2Error_zero_of_tendsto_lossTotal`, `exists_ann_tanh_seq_lossTotal_and_linfL2Error_zero` |
| Discrete PINN losses & Tests I–II (Section 5, Eq. (5.1)) | `discreteLossGE`, `discreteLossIC`, `discreteLossBC`, `discreteLossTotal`, `discreteLossIC_eq_physicsLoss`, `testIRho0`, `testITemp0`, `testIInit`, `testIIInflow`, `relativeDensityError` |
| Appendix A parity system & diffusion limit (Eqs. (6.2)–(6.4)) | `evenParity`, `oddParity`, `parityDensity`, `half_integral_eq_parityDensity`, `IsDiffusiveRelaxationSystem`, `isTransportPDE_iff_isDiffusiveRelaxationSystem`, `integral_parityRelaxation_eq_zero`, `diffusiveLimit_ficksLaw_and_diffusionPDE` |
| Appendix B adaptive weights (Algorithm 1) | `maxAbsGrad`, `meanAbsGrad`, `instantaneousBalancingWeight`, `emaWeightStep`, `adaptiveWeightSeq`, `adaptiveWeightSeq_pos` |
| Non-degenerate classical transport solution witness | `polyTransportSol`, `isTransportPDE_polyTransportSol`, `isInflowTransportSol_polyTransportSol`, `exists_nondegenerate_inflowTransportSol_and_ann_seq`, `polyTransportSol_diffusiveLimit` |
| Formalization notes & compiling counterexamples | `## Formalization Notes`, `inflowBoundaryLoss_fullVelocity_ne_zero`, `discreteLossGE_and_collisionOp_counterexamples`, `emaWeightStep_self_update_ne` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2102_12408
lake exe axioms --module Papers.arxiv_2102_12408
```
