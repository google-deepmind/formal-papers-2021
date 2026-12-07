# A Petrov–Galerkin Method for Nonlocal Convection-Dominated Diffusion Problems (`arXiv:2107.07080v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Source**: Yu Leng, Xiaochuan Tian, Leszek Demkowicz, Hector Gomez, and John T. Foster, *"A Petrov-Galerkin method for nonlocal convection-dominated diffusion problems"*, `arXiv:2107.07080v1` (DOI: `10.1016/j.jcp.2021.110919`).

None. All compiled mathematical definitions, operator identities, assumptions, lemmas, theorems, and closed-form manufactured-solution forcing expressions in `arXiv:2107.07080v1` hold as stated and are formalized directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

*Minor typographical note (no statement modification required)*: In Equation (9) (`main.tex:263`), the trailing differential in the integral over $B_\delta(\mathbf{x})$ is printed as $d\mathbf{x}$ where the integrand variable is $\mathbf{y}$ ($d\mathbf{y}$), matching the standard convention used throughout the rest of Section 3.

## Source & Attribution

- **Title**: *A Petrov-Galerkin method for nonlocal convection-dominated diffusion problems*
- **Author(s)**: Yu Leng, Xiaochuan Tian, Leszek Demkowicz, Hector Gomez, John T. Foster
- **Copyright**: Copyright © 2021 Yu Leng, Xiaochuan Tian, Leszek Demkowicz, Hector Gomez, John T. Foster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.07080v1 (`arXiv:2107.07080v1`); DOI: https://doi.org/10.1016/j.jcp.2021.110919; arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized analytical content**:
  1. **Abstract optimal-test and discrete mixed Petrov–Galerkin theory (Section 2)**: optimal test norm $\|v\|_{\mathrm{opt}, V} = \sup_{\|u\|_U = 1} |b(u, v)|$, optimal test space `OptimalTestSpace`, exact unit Banach–Nečas–Babuška inf–sup constant $\alpha = 1$ and dual isometry $U \simeq_{\mathrm{iso}} V_{\mathrm{opt}}^*$, trial-to-test operator $T : U \to V$, ideal Petrov–Galerkin energy-orthogonal best approximation, and discrete mixed / minimal-residual Petrov–Galerkin formulation (`IsDiscreteMixedSol`, unique solvability, residual identity, equal-dimension collapse to standard Petrov–Galerkin, equivalence to ideal PG when $V_h = V$, and Fortin quasi-optimality).
  2. **Nonlocal vector calculus and convection-diffusion weak forms in dimension $d \ge 1$ (Sections 3.1–3.2)**: interaction collar $\Omega_{\mathcal{I}_\delta}$ and extended domain $\Omega_\delta = \Omega \cup \Omega_{\mathcal{I}_\delta}$ (`NonlocalPDE.interactionDomain`, `NonlocalPDE.extendedDomain`), volume-constrained nonlocal energy Hilbert space $S_\delta(\Omega)$ (`NonlocalPDE.NonlocalEnergySpace`) with nonlocal Poincaré inequality, scaled radial diffusive and convective kernels coupled by $\gamma^{\mathrm{conv}}(r) = (r / \eta) \gamma^{\mathrm{diff}}(r)$, nonlocal diffusion $\mathcal{L}_\delta$, nonlocal gradient $\mathcal{G}_\delta$, nonlocal divergence $\mathcal{D}_\delta$, integration-by-parts identities $(\mathbf{b} \cdot \mathcal{G}_\delta u, v)_{L^2(\Omega)} = -(u, \mathcal{D}_\delta(\mathbf{b} v))_{L^2(\Omega)}$ and $a(u, v) = (-\mathcal{L}_\delta u, v)_{L^2(\Omega)}$, self-adjointness of $\mathcal{L}_\delta$, continuous $L^2(\Omega)$ operator lifts, and both the convective-gradient weak form $b(u, v)$ and its divergence-form counterpart.
  3. **Optimal test space norm characterizations and well-posedness (Sections 3.3–3.4)**: central constant-velocity full-ball assumption (`IsCentralVelocity`, volume ratio $\eta = 1$) and variable-velocity hemispherical upwind assumption (`IsHemisphericalUpwindVelocity`, volume ratio $\eta = 1/2$, constant-velocity divergence cancellation $\mathcal{D}_\delta(\mathbf{b}) = 0$), finiteness of $\sup_{u \neq 0} |b(u, v)| / \|u\|_U$, explicit quadratic formulas $\|v\|_{\mathrm{opt}, V}^2 = \varepsilon^2 \|v\|_{S_\delta(\Omega)}^2 + (\mathcal{D}_\delta(\mathbf{b} v), (-\mathcal{L}_\delta)^{-1} \mathcal{D}_\delta(\mathbf{b} v))$ (central) and $\|v\|_{\mathrm{opt}, V}^2 = \varepsilon^2 \|v\|_{S_\delta(\Omega)}^2 + 2\varepsilon (\mathbf{b} \cdot \mathcal{G}_\delta v, v) + (\mathcal{D}_\delta(\mathbf{b} v), (-\mathcal{L}_\delta)^{-1} \mathcal{D}_\delta(\mathbf{b} v))$ (upwind), definiteness of $b(u, v)$, and Banach–Nečas–Babuška well-posedness with exact norm preservation $\|u\|_U = \|f_\delta\|_{V_{\mathrm{opt}}^*}$ for every $\varepsilon > 0$, instantiated on concrete one-dimensional central and upwind witnesses.
  4. **One-dimensional approximate optimal test norm, discretization, and manufactured solutions (Section 4)**: Lax–Milgram realization of $(-d^2/dx^2)^{-1}$ on $H_0^1(0, 1)$ (`TauCeti.W1p0`) and proof of $(v', (-d^2/dx^2)^{-1} v') = \|v - \overline{v}\|_{L^2(0, 1)}^2$, the approximate optimal test Hilbert space `ApproxOptTestSpace` carrying $\|v\|_{\mathrm{app}, V} = (\varepsilon^2 \|v\|_{S_\delta(0, 1)}^2 + \|v - \overline{v}\|_{L^2(0, 1)}^2)^{1/2}$, extended partitions of $(-\delta, 1 + \delta)$ and the seven-element initial mesh, exact element–horizon ball intersections $K_j \cap B_\delta(x_p)$, conforming piecewise-polynomial trial and enriched test spaces $U_h \subseteq V_h$ inside $S_\delta(0, 1)$ with unconditional discrete mixed Petrov–Galerkin solvability under both $\|\cdot\|_{\mathrm{eng}, V}$ and $\|\cdot\|_{\mathrm{app}, V}$, and exact analytical evaluations for both manufactured solutions ($u(x) = x^5$ with $O(\delta^2)$ local-limit consistency and the boundary-layer profile $u(x) = (e^{(x - 1)/\varepsilon} - 1)/(e^{-1/\varepsilon} - 1)$).
- **Empirical / floating-point tables**: Empirical floating-point convergence tables, Dörfler adaptive refinement run logs, and numerical solution plots in Section 4 and the Appendices are computational experiments rather than analytical theorems; all analytical identities, discrete spaces, quadrature domain intersections, and closed-form manufactured forcing formulas underlying Section 4 are formalized.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2107_07080.lean` | Top-level umbrella re-exporting all modules of `Papers.arxiv_2107_07080` |
| `Papers/arxiv_2107_07080/Operators.lean` | Unit direction vectors, admissible influence regions, scaled kernel bounds, and nonlocal operators $\mathcal{L}_\delta$, $\mathcal{G}_\delta$, $\mathcal{D}_\delta$ |
| `Papers/arxiv_2107_07080/Adjoints.lean` | Product-measure representations, nonlocal gradient-divergence skew-adjointness, energy identity, and diffusion self-adjointness |
| `Papers/arxiv_2107_07080/OperatorLifts.lean` | Continuous linear $L^2(\Omega)$ lifts `nlConvectCLM` and `nlDivProdLp` on $S_\delta(\Omega)$ |
| `Papers/arxiv_2107_07080/WeakForm.lean` | `IsCentralVelocity`, `IsHemisphericalUpwindVelocity`, hemisphere volume ratio $1/2$, constant-velocity divergence vanishing, `confusionBilin`, and `divConfusionBilin` |
| `Papers/arxiv_2107_07080/OptimalTestCharacterizations.lean` | Inverse negative diffusion `invNegL`, optimal test Riesz map, boundedness, explicit norm-squared identities, upwind decomposition, and definiteness |
| `Papers/arxiv_2107_07080/WellPosedness.lean` | Definiteness of $b(u, v)$, Banach–Nečas–Babuška well-posedness (`α = 1`, `‖u‖_U = ‖f_δ‖_{V*}`), $L^2(\Omega)$ forcing, ideal PG best approximation, and 1D central/upwind witnesses |
| `Papers/arxiv_2107_07080/LocalOpt.lean` | Homogeneous Dirichlet inverse `dirichletInv1D`, local-limit identity `localOptIdentity`, and `ApproxOptTestSpace` (`‖·‖_{\mathrm{app}, V}`) |
| `Papers/arxiv_2107_07080/OneDimMeshes.lean` | Extended meshes on $(-\delta, 1 + \delta)$, 7-element initial mesh, and element–horizon ball intersection `elementHorizonInter` |
| `Papers/arxiv_2107_07080/OneDimFemSpaces.lean` | Conforming/discontinuous polynomial subspaces of $S_\delta(0, 1)$, $P^1_0$/$P^2_0$ dimensions, 1D operator unification, and unconditional discrete mixed PG solvability |
| `Papers/arxiv_2107_07080/ManufacturedSolutions.lean` | Exact 1D constant-kernel nonlocal operator evaluations and local-limit consistency for $u(x) = x^5$ and the sharp-gradient exponential solution |
