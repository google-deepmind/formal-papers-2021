# Partially Explicit Time Discretization for Nonlinear Time Fractional Diffusion Equations (`arXiv:2110.13248v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Wenyuan Li, Anatoly Alikhanov, Yalchin Efendiev, and Wing Tat Leung, *"Partially Explicit Time Discretization for Nonlinear Time Fractional Diffusion Equations"* (`arXiv:2110.13248v1`).

## Source & Attribution

- **Title**: *Partially Explicit Time Discretization for Nonlinear Time Fractional Diffusion Equations*
- **Author(s)**: Wenyuan Li, Anatoly Alikhanov, Yalchin Efendiev, Wing Tat Leung
- **Copyright**: Copyright © 2021 Wenyuan Li, Anatoly Alikhanov, Yalchin Efendiev, Wing Tat Leung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.13248 (`arXiv:2110.13248`); DOI: https://doi.org/10.1016/j.cnsns.2022.106440; Elsevier Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes the Lin–Xu L1 Caputo time discretization and piecewise-linear interpolant exactness; the Kac–Murdock–Szegő and Bernstein–Hausdorff–Widder memory coercivity lemma (Lemma 2.1); Sections 3.1–3.3 implicit, explicit, and partially explicit energy stability theorems (including the sharp repair and genuine-Sobolev counterexample for the Section 3.3 printed inequality); Section 4.1 weighted $H^1_0(\Omega)$ spectral auxiliary spaces $V_{\mathrm{aux}}$, $V_{\mathrm{aux},2}$, Brezzi saddle-point multiscale spaces $V_{\mathrm{cem}}$ and $V_{H,2}$, strengthened Cauchy–Schwarz inequality ($\gamma < 1$), and $O(H^2)$ contrast-free mesh-scaling stability; Section 4.2–4.3 linear diffusion potential, a genuine variational quartic nonlinear diffusion potential (noting that Section 4.3's specific operator $f(u) = -\nabla\cdot(\kappa(1+u^2)\nabla u)$ is non-variational due to its non-symmetric linearization), Langmuir and cubic bistable reaction laws, and singular step-jump sources; and an end-to-end 2D high-contrast ($10^6$ vs $1$) dyadic synthesis theorem (`joint_multiscale_fractional_diffusion_synthesis`).
- **Numerical figures**: The experimental PDE plots and convergence curves in Section 4 (`Figures 4.1–4.15` in `paper1.tex`) illustrate numerical simulations and do not state standalone theorems. All multiscale spaces, linear diffusion and reaction potentials, singular sources, and stability conditions underlying those experiments are formalized; for Section 4.3's non-variational operator $f(u) = -\nabla\cdot(\kappa(1+u^2)\nabla u)$ (whose weak linearization is non-symmetric and cannot arise as the Fréchet derivative of a $C^2$ functional), `NonlinearDiffusion` formalizes the closely related genuine variational quartic energy $F(u) = \frac{1}{2}\int_\Omega \kappa |\nabla u|^2 + \frac{1}{4}\int_\Omega \kappa u^2 |\nabla u|^2$ and its smooth ball-cutoff regularization.

## Module Map

### Shared Library Extensions (`PaperLib.NumericalAnalysis.CaputoDifference`)

| Module | Contents |
| :--- | :--- |
| `PaperLib.NumericalAnalysis.CaputoDifference.L1Weights` | Unnormalized Lin–Xu L1 quadrature weights $b_k^{(\alpha)}$, complete monotonicity, Hausdorff–Bernstein–Widder probability representation, and vector-valued difference operator $\delta_t^\alpha u^{k+1}$. |
| `PaperLib.NumericalAnalysis.CaputoDifference.L1Interpolant` | Continuous piecewise-linear grid interpolant $\Pi_{\Delta t} u$ and exact Caputo derivative identity at grid nodes. |
| `PaperLib.NumericalAnalysis.CaputoDifference.L1Coercivity` | Kac–Murdock–Szegő Cholesky identity, Toeplitz positive definiteness, unconditional $\frac{1}{2}$-coercivity (`sum_inner_caputoL1Diff_ge`), and uniform sharpness at $N = 1$. |

### Paper Formalization (`Papers.arxiv_2110_13248`)

| Module | Source Section | Main Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2110_13248.QuinticCutoff` | Sec. 4.3 | $C^2$ quintic Hermite cutoff `cutoffQuintic` and first/second derivative bounds. |
| `Papers.arxiv_2110_13248.PermeabilityForms` | Sec. 2, 4.1 | High-contrast permeability classes, weighted $L^2$ form $s$, weighted Dirichlet form $a$, and Poincaré coercivity on `TauCeti.W1p0`. |
| `Papers.arxiv_2110_13248.VariationalPotentials` | Sec. 2 | `IsDiffusionPotential`, `IsReactionPotential`, quadratic potentials, and forward/backward segment Taylor identities. |
| `Papers.arxiv_2110_13248.WeightedSobolev` | Sec. 2, 4.1 | Weighted energy Hilbert space `WeightedH10`, Gelfand pivot embedding `weightedValueL`, $C^2$ Dirichlet energy `weightedDirichletEnergy`, and subdomain zero-extensions. |
| `Papers.arxiv_2110_13248.ConcreteDomains` | Sec. 2, 4 | Unit interval `unitInterval1D`, unit square `unitSquare2D`, finite-measure instances, and disjoint-support smooth bump constructions. |
| `Papers.arxiv_2110_13248.ReactionPotentials` | Sec. 2, 4 | Bounded-Hessian densities `IsBoundedHessianDensity`, $L^2(\mu)$ Nemytskii potential/reaction/Hessian, and Fréchet derivative bounds. |
| `Papers.arxiv_2110_13248.ReactionLaws` | Sec. 2, 4.2–4.3 | Pullback $C^2$ Nemytskii calculus on $L^\infty$-bounded maps, quadratic, Langmuir, and cubic bistable densities, and singular step-jump source `indicatorSourceLp`. |
| `Papers.arxiv_2110_13248.SubspaceConstants` | Sec. 3.3 | Strengthened Cauchy–Schwarz constant `subspaceCosine` ($\gamma < 1$), `crossVariationConst` ($C_2(\xi)$), and `subspaceRayleighSup`. |
| `Papers.arxiv_2110_13248.ImplicitExplicitStability` | Sec. 2, 3.1–3.2 | Lemma 2.1 (`l1CaputoMemoryInner_ge`), implicit scheme stability (`implicit_energy_stability`), and explicit scheme stability (`explicit_energy_stability`). |
| `Papers.arxiv_2110_13248.PartiallyExplicitStability` | Sec. 3.3 | Coupled splitting `IsPartiallyExplicitCaputoScheme`, sharp squared stability theorem (`partially_explicit_energy_stability`), unit-bound repair, and $O(H^2)$ mesh scaling. |
| `Papers.arxiv_2110_13248.SchemeCounterexample` | Sec. 3.3 | Concrete Sobolev counterexample (`exists_counterexample_printed_partially_explicit_stability`) refuting the un-squared printed stability condition. |
| `Papers.arxiv_2110_13248.NonlinearDiffusion` | Sec. 4.3 | Genuine variational quartic nonlinear diffusion energy $F(u) = \frac{1}{2}\int\kappa|\nabla u|^2 + \frac{1}{4}\int\kappa u^2|\nabla u|^2$ (a variational counterpart to the non-variational Section 4.3 operator $-\nabla\cdot(\kappa(1+u^2)\nabla u)$) and smooth ball-cutoff regularization satisfying `IsDiffusionPotential`. |
| `Papers.arxiv_2110_13248.SobolevModels` | Sec. 2, 4.2–4.3 | Verification of `IsDiffusionPotential` for `weightedDirichletEnergy` and `IsReactionPotential` for Langmuir and cubic laws on finite-dimensional $L^\infty$ subspaces. |
| `Papers.arxiv_2110_13248.MultiscaleSpaces` | Sec. 4.1 | `CoarseMultiscalePartition`, compact inverse spectral operators, Galerkin spaces $V_{\mathrm{aux}}^{(i)}$ and $V_{\mathrm{aux}}$, $s$-orthogonal projector $\Pi$, and $V = V_{\mathrm{aux}} \oplus \tilde{V}$. |
| `Papers.arxiv_2110_13248.MultiscaleCEM` | Sec. 4.1.1 | Oversampling Brezzi saddle-point construction of `cemLocalBasisFun`, `cemSubspaceVcem` ($V_{\mathrm{cem}}$), linear independence, and $V = V_{\mathrm{cem}} \oplus \tilde{V}$. |
| `Papers.arxiv_2110_13248.MultiscaleAuxiliary2` | Sec. 4.1.2 | Kernel spectral eigenproblem on $V(K_i) \cap \tilde{V}$ (Eq. (4.1)), `galerkinLocal2Eigenbasis`, `globalAux2Subspace` ($V_{\mathrm{aux},2}$), and `oversamplingAux2Subspace`. |
| `Papers.arxiv_2110_13248.MultiscaleCEM2` | Sec. 4.1.2 | Two-multiplier Brezzi saddle-point construction of `cem2LocalBasisFun` and `multiscaleAuxSubspaceVH2` ($V_{H,2} \le \tilde{V}$), and disjointness from $V_{\mathrm{cem}}$. |
| `Papers.arxiv_2110_13248.MultiscaleCEMStability` | Sec. 3.3, 4.1.2 | Contrast-free CEM strengthened Cauchy–Schwarz (`subspaceCosine_cem_lt_one`) and implicit/partially explicit energy stability on $(V_{\mathrm{cem}}, V_{H,2})$. |
| `Papers.arxiv_2110_13248.DyadicPartition2D` | Sec. 4 | Concrete $2 \times 2$ dyadic partition `dyadicPartition2D` of $(0, 1)^2$, $10^6$-contrast channel permeability, 2D local spaces, and nontriviality of $V_{\mathrm{cem}}$ and $V_{H,2}$. |
| `Papers.arxiv_2110_13248.MultiscaleSynthesis` | Sec. 2–4 | End-to-end joint instantiation `joint_multiscale_fractional_diffusion_synthesis` on $(0, 1)^2$. |

## Formalization Notes

Four minor typographical or algebraic discrepancies were identified in the compiled LaTeX source (`paper1.tex`, `arXiv:2110.13248v1`). In particular, the Section 3.3 stability inequality prints an un-squared cross-variation ratio $\bar{C}_2 / \bar{c}$ instead of $\bar{C}_2^2 / \bar{c}$; a formal counterexample for the un-squared form when $\bar{C}_2 > 1$ is proved in `Papers.arxiv_2110_13248.SchemeCounterexample`, and the sharp condition with $\bar{C}_2^2 / \bar{c}$ (along with the unit-bound case $\bar{C}_2 \le 1$, which covers the quadratic Dirichlet energy used in Section 4) is proved in `Papers.arxiv_2110_13248.PartiallyExplicitStability`.

### 1. Section 3.3 Printed Stability Constant (`\bar{C}_2 / \bar{c}` vs. `\bar{C}_2^2 / \bar{c}`)

- **Location**: `paper1.tex`, Equation `(3.3)` (lines 411–415), unnumbered display at line 505, Equation `(3.4)` (lines 515–520), and line 521 (`arXiv:2110.13248v1`).
- **Source statement**: The Section 3.3 stability theorem and its Young's inequality step state
  $$\frac{\bar{C}_2}{\bar{c}} \sup_{v_2 \in V_{H,2}} \frac{\|v_2\|_V^2}{\|v_2\|^2} \le \frac{1 - \gamma}{\alpha_0} - B(1 + \gamma)$$
  from the step
  $$\bar{C}_2 \|u^{k+1} - u^k\|_V \|u_2^{k+1} - u_2^k\|_V \le \frac{\bar{c}}{2} \|u^{k+1} - u^k\|_V^2 + \frac{\bar{C}_2}{2\bar{c}} \|u_2^{k+1} - u_2^k\|_V^2.$$
- **Discrepancy**: Completing the square in Young's inequality gives coefficient $\frac{\bar{C}_2^2}{2\bar{c}}$, not $\frac{\bar{C}_2}{2\bar{c}}$, so the sharp stability condition requires $\frac{\bar{C}_2^2}{\bar{c}}$ in place of $\frac{\bar{C}_2}{\bar{c}}$.
- **Formalized counterexample and repair**:
  - `Papers.arxiv_2110_13248.exists_counterexample_printed_partially_explicit_stability` and `Papers.arxiv_2110_13248.not_forall_partially_explicit_energy_stability_printed` (`SchemeCounterexample.lean`) construct a concrete one-step counterexample on `WeightedH10 unitInterval1D (fun _ ↦ 1)` with `γ = 0`, `B = 1`, `α = 1 / 2`, and `c̄ = C̄₂ = μ > 2` in which the printed un-squared condition holds with equality while `F(u¹) + G(u¹) = 3 / 2 > 0 = F(u⁰) + G(u⁰)`.
  - `Papers.arxiv_2110_13248.partially_explicit_energy_stability` (`PartiallyExplicitStability.lean`) proves energy stability under the sharp squared factor `C̄₂² / c̄`.
  - `Papers.arxiv_2110_13248.partially_explicit_energy_stability_of_crossBound_le_one` (`PartiallyExplicitStability.lean`) verifies that whenever `C̄₂ ≤ 1` (in particular for the weighted Dirichlet energy `F(u) = (1 / 2) ∫ κ |∇u|²` with `c = C = 1`), `C̄₂² ≤ C̄₂`, so the printed inequality implies the sharp bound and yields stability.

### 2. Section 3.2 Proof Sign Typo (`+ G(u^0)` vs. `- G(u^0)`)

- **Location**: `paper1.tex`, line 385 (`arXiv:2110.13248v1`).
- **Discrepancy**: In the penultimate display of the Section 3.2 explicit-scheme stability proof, the right-hand side prints `+ F(u^{N+1}) + G(u^{N+1}) - F(u^0) + G(u^0)` instead of `- F(u^0) - G(u^0)`. Both Theorem 3.2 (line 357) and the concluding line of the proof (line 388) use the intended inequality `F(u^{N+1}) + G(u^{N+1}) ≤ F(u^0) + G(u^0)`, which is proved in `Papers.arxiv_2110_13248.explicit_energy_stability` (`ImplicitExplicitStability.lean`).

### 3. Section 4.1.1 CEM Multiplier Domain (`V_{aux}` vs. `V_{aux}(K_i^+)`)

- **Location**: `paper1.tex`, lines 612–616 (`arXiv:2110.13248v1`).
- **Discrepancy**: The oversampling saddle-point system tests the constraint equation against `\nu \in V_{aux}(K_i^+)` while writing `\mu_j^{(i)} \in V_{aux}` in line 616. Because the dual Lagrange multiplier matches the constraint space in Brezzi's saddle-point system, the well-posed multiplier lies in the localized subspace `V_{aux}(K_i^+)`, which embeds into `V_{aux}` (`cemLocalMultiplier_mem_globalAuxSubspace` in `MultiscaleCEM.lean`) and satisfies the same variational equation against all `v ∈ V(K_i^+)` under coarse oversampling compatibility (`IsCoarseOversampling`).

### 4. Section 4.1.1 CEM Evolution Equation Time Derivative Order

- **Location**: `paper1.tex`, unnumbered display at line 626 (`arXiv:2110.13248v1`).
- **Discrepancy**: The unnumbered display at line 626 prints `\partial u_{cem} / \partial t` instead of the fractional Caputo derivative `\partial^\alpha u_{cem} / \partial t^\alpha` matching Equation `(2.1)` (lines 188–192) and Section 3.1. The fractional L1 Caputo implicit CEM scheme and its energy stability are formalized in `Papers.arxiv_2110_13248.cem_implicit_energy_stability` (`MultiscaleCEMStability.lean`).
