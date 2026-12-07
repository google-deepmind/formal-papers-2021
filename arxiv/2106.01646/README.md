# Towards Coercive Boundary Element Methods for the Wave Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank,
*Towards coercive boundary element methods for the wave equation* (`arXiv:2106.01646v1`).

## Source & Attribution

- **Title**: *Towards coercive boundary element methods for the wave equation*
- **Author(s)**: Olaf Steinbach, Carolina Urzúa-Torres, Marco Zank
- **Copyright**: Copyright © 2021 Olaf Steinbach, Carolina Urzúa-Torres, Marco Zank (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.01646 (`arXiv:2106.01646v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formal definitions, mapping and isomorphism theorems, ellipticity and coercivity estimates, fractional Sobolev spaces, piecewise-constant/linear boundary element spaces, approximation and inverse inequalities, Galerkin BEM error estimates, direct BIE/BEM linear systems, and analytical benchmark solutions (`u_1` and `u_2`) in Sections 1–5 are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Empirical floating-point eigenvalue plots (`Figure 1`) and numerical convergence tables (`Tables 1–2`) are computational experiments outside the formal scope, while the underlying analytical statements—including both the conditional spectral-bound statement and an unconditional proof of the coercivity bound via the Haagerup–de la Harpe numerical radius inequality—are proved in Lean.

## Formalization Notes

None.

## Module Map

- `Papers.arxiv_2106_01646` (`Papers/arxiv_2106_01646.lean`): root export module.
- `Papers.arxiv_2106_01646.Potential` (`Papers/arxiv_2106_01646/Potential.lean`): Section 2 (``, ``, ``, ``) — causal single-layer potential $\widetilde{V}w$, wave equation and initial/boundary trace verification, causal shift $S_L$, forward/backward Volterra operators $\partial_t^{-1}, \overline{\partial}_t^{-1}$, and boundary integral operators $\partial_t V, V$ on $L^2(\Sigma)$.
- `Papers.arxiv_2106_01646.Energetic` (`Papers/arxiv_2106_01646/Energetic.lean`): Section 2 (``, ``, ``) — energetic bilinear form $a(w, v)$, continuity estimate, causal time slices $n = \lceil T / L \rceil$, $L^2(\Sigma)$-ellipticity, and Lax–Milgram isomorphism $\partial_t V : L^2(\Sigma) \simeq_L L^2(\Sigma)$.
- `Papers.arxiv_2106_01646.SobolevDuals` (`Papers/arxiv_2106_01646/SobolevDuals.lean`): Section 2 (``, ``, ``) — boundary Sobolev spaces $H^1_{0,}(\Sigma)$ and $H^1_{,0}(\Sigma)$, isomorphism $V : L^2(\Sigma) \simeq_L H^1_{0,}(\Sigma)$, dual ellipticity of $-\overline{\partial}_t^{-1} V$, and extended isomorphism $V : [H^1_{,0}(\Sigma)]' \simeq_L L^2(\Sigma)$.
- `Papers.arxiv_2106_01646.EnergySpaces` (`Papers/arxiv_2106_01646/EnergySpaces.lean`): Sections 2–3 — half-order boundary Sobolev spaces $H^{1/2}_{0,}(\Sigma)$ and $H^{1/2}_{,0}(\Sigma)$, dual norm representation in $[H^{1/2}_{,0}(0, T)]'$, and isometric extensions of $\partial_t^{-1}$ and $\mathcal{H}_T$.
- `Papers.arxiv_2106_01646.EnergyInterpolation` (`Papers/arxiv_2106_01646/EnergyInterpolation.lean`): Section 2 (``) — Hilbert-space $\theta = 1/2$ spectral interpolation, isomorphism $V : [H^{1/2}_{,0}(\Sigma)]' \simeq_L H^{1/2}_{0,}(\Sigma)$, and inf-sup stability.
- `Papers.arxiv_2106_01646.ModifiedHilbertWave` (`Papers/arxiv_2106_01646/ModifiedHilbertWave.lean`): Sections 3–4 (``, ``, ``, ``, ``, ``) — half-integer Fourier series, modified Hilbert transformation $\mathcal{H}_T$, Cauchy–Schwarz bound, bilinear form $a_{\mathcal{H}_T}$, Fourier coupling matrix $C_m$ ellipticity, and conditional/unconditional coercivity.
- `Papers.arxiv_2106_01646.HilbertKernel` (`Papers/arxiv_2106_01646/HilbertKernel.lean`): Section 3 — continuous embeddings $H^1_{0,} \hookrightarrow H^{1/2}_{0,}$ and $H^1_{,0} \hookrightarrow H^{1/2}_{,0}$, interpolation bounds, and log-tan integral kernel representation of $\langle \partial_t u, \mathcal{H}_T z \rangle_{(0, T)}$.
- `Papers.arxiv_2106_01646.NeumannDirichletBasis` (`Papers/arxiv_2106_01646/NeumannDirichletBasis.lean`): Sections 2 & 5 — Neumann cosine and Dirichlet sine orthonormal bases of $L^2(0, T)$ and Volterra integration-by-parts identities.
- `Papers.arxiv_2106_01646.SobolevScale` (`Papers/arxiv_2106_01646/SobolevScale.lean`): Section 5 — spectral Sobolev spaces $H^s(0, T)$ and $H^s(\Sigma)$ ($s \ge 0$), isometric bridge to `TauCeti.W1p` at $s = 1$, frequency-split lemma, and $O(k^{-1})$ Fourier-decay criterion.
- `Papers.arxiv_2106_01646.MeshSpaces` (`Papers/arxiv_2106_01646/MeshSpaces.lean`): Sections 4–5 — time-interval meshes, quasi-uniformity, piecewise-constant spaces $S_h^0(0, T)$ and $S_h^0(\Sigma)$ with $L^2$-projections $P_h$, and continuous left-zero piecewise-linear space $S_h^1(0, T)$ with $L^2$-projection $Q_h$.
- `Papers.arxiv_2106_01646.PiecewiseConstApprox` (`Papers/arxiv_2106_01646/PiecewiseConstApprox.lean`): Section 5 — $L^2$ and $[H^{1/2}_{,0}]'$ approximation error estimates for $P_h$ on $H^s(0, T)$ and $H^s(\Sigma)$ ($s \in [0, 1]$).
- `Papers.arxiv_2106_01646.InverseInequality` (`Papers/arxiv_2106_01646/InverseInequality.lean`): Section 4 — discrete inverse inequality on quasi-uniform meshes for $S_h^0(0, T)$ and $S_h^0(\Sigma)$ via element-supported tent bubble functions.
- `Papers.arxiv_2106_01646.GalerkinBEM` (`Papers/arxiv_2106_01646/GalerkinBEM.lean`): Section 4 (``, ``) — unique solvability of the continuous variational formulation, Galerkin BEM and Céa's lemma, and energy-norm and $L^2(\Sigma)$ a priori error estimates on $S_h^0(\Sigma)$.
- `Papers.arxiv_2106_01646.DirectPotential` (`Papers/arxiv_2106_01646/DirectPotential.lean`): Section 5 (``) — causal double-layer potential $\widetilde{W}g$, one-sided boundary traces and jump relations, Green's representation formula, and direct boundary integral equation $V w = (\frac{1}{2} I + K) g$.
- `Papers.arxiv_2106_01646.DirectBEM` (`Papers/arxiv_2106_01646/DirectBEM.lean`): Section 5 (``, ``) — energy-space direct BIE, piecewise-linear RHS projection $Q_h$, direct Galerkin BEM with perturbation estimate, and equivalence with the invertible global linear system $V_h \underline{w} = \underline{g}$.
- `Papers.arxiv_2106_01646.BenchmarkSolutions` (`Papers/arxiv_2106_01646/BenchmarkSolutions.lean`): Section 5 — smooth benchmark $u_1$ ($w_1 \in H^1(\Sigma)$, $O(h)$ convergence) and singular benchmark $u_2$ ($w_2 \in H^s(\Sigma)$ for $s < 1/2$, $O(h^s)$ convergence), plus direct Galerkin BEM and linear system instantiations.
- Reusable supporting library modules:
  - `PaperLib.Analysis.Fourier.ModifiedHilbert`: half-integer sine and cosine Hilbert bases on $L^2(0, T)$, modified Hilbert transformation $\mathcal{H}_T : L^2(0, T) \simeq_{li} L^2(0, T)$, and Volterra integral operators.
  - `PaperLib.Analysis.InnerProductSpace.NilpotentNumericalRadius`: Haagerup–de la Harpe numerical radius and symmetrized operator norm bounds for nilpotent contractions.
