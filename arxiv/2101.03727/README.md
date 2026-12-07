# Computer-Assisted Proof for the Stationary Solution Existence of the Navier--Stokes Equation over 3D Domains

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of Xuefeng Liu, Mitsuhiro T. Nakao, and Shin'ichi Oishi, *Computer-assisted proof for the stationary solution existence of the Navier--Stokes equation over 3D domains* (`arXiv:2101.03727v2`).

## Formalization Notes

All references below are to `manuscript.tex` (`arXiv:2101.03727v2`, *Computer-assisted proof for the stationary solution existence of the Navier--Stokes equation over 3D domains*, by Xuefeng Liu, Mitsuhiro T. Nakao, and Shin'ichi Oishi).

### 1. Theorem 3 (Section 2.1, lines 261–288): Missing $\|\mathcal{A}^{-1}\|_{V^\ast, V}$ Scaling Factor

- **Statement in manuscript (line 276)**: Under the assumptions of Theorem 3, the manuscript states
  $$\|\mathcal{F}'[\hat{u}]^{-1}\|_{V^\ast, V} \le \|R\|_2.$$
- **Note**: By definition $\mathcal{F}'[\hat{u}] = \mathcal{A} - \mathcal{N}'[\hat{u}] = \mathcal{A}(I - \mathcal{A}^{-1}\mathcal{N}'[\hat{u}])$. The $2 \times 2$ spectral norm $\|R\|_2$ bounds $\|(I - \mathcal{A}^{-1}\mathcal{N}'[\hat{u}])^{-1}\|_{L(V, V)}$, whereas
  $$\|\mathcal{F}'[\hat{u}]^{-1}\|_{V^\ast, V} \le \|R\|_2 \, \|\mathcal{A}^{-1}\|_{V^\ast, V},$$
  which equals $\|R\|_2 / \varepsilon$ when $\langle \mathcal{A} u, v \rangle = \varepsilon \langle u, v \rangle_V$. When $0 < \varepsilon < 1$ and $\mathcal{N}'[\hat{u}] = 0$ with $\tau = 1$, we have $\kappa = 0 < 1$ and $\|R\|_2 = 1$, whereas $\|\mathcal{F}'[\hat{u}]^{-1}\|_{V^\ast, V} = 1 / \varepsilon > 1 = \|R\|_2$. Note that in Section 5 (`manuscript.tex`, line 1013), the manuscript reports $K = 2.2090$ at $\varepsilon = 0.25$ without the $1/\varepsilon = 4$ factor.
- **Counterexample and repaired formalization**:
  - Counterexample: `Papers.arxiv_2101_03727.exists_nakao_unscaled_viscosity_counterexample` in `Papers/arxiv_2101_03727/NakaoInverseBound.lean` constructs an explicit real Hilbert-space instance with nontrivial $V_h, V_h^\perp$, compact injective embedding $\iota = \mathrm{id}$, $\varepsilon = 1/2$, $\tau = 1$, $\nu_1 = \nu_2 = \nu_3 = 0$, $C_{h,\mathcal{A}} = 2$, and $\kappa = 0 < 1$ where $\|R\|_2 = 1 < 2 = \|(\mathcal{A} - \mathcal{N}')^{-1}\|_{V^\ast, V}$.
  - Amended statements: `Papers.arxiv_2101_03727.nakao_inverse_norm_of_x_factorization` (`\|(\mathcal{A} - \mathcal{N}')^{-1}\| \le \|R\|_2 \|\mathcal{A}^{-1}\|`) and `Papers.arxiv_2101_03727.nakao_inverse_norm_of_viscosity` (`\|(\mathcal{A} - \mathcal{N}')^{-1}\| \le \|R\|_2 / \varepsilon`) in `Papers/arxiv_2101_03727/NakaoInverseBound.lean`.

### 2. Theorem 3 (Section 2.1, equations (6)–(7), lines 266–267): Pivot $X$-Norm vs. Dual $V^\ast$-Norm

- **Statement in manuscript (lines 266–267)**: Equations (6) and (7) are stated using the dual norm $\|\cdot\|_{V^\ast}$:
  $$\|\mathcal{N}'[\hat{u}]\mathbf{u}\|_{V^\ast} \le \nu_2 \|\mathbf{u}\|_V \quad \forall \mathbf{u} \in V, \qquad \|\mathcal{N}'[\hat{u}]\mathbf{u}_c\|_{V^\ast} \le \nu_3 \|\mathbf{u}_c\|_V \quad \forall \mathbf{u}_c \in V_h^\perp.$$
- **Note**: Equation (4) (line 254) bounds $\|(I - P_h)(\mathcal{A}^{-1} f)\|_V \le C_{h,\mathcal{A}} \|f\|_X$ in terms of the pivot Hilbert space norm $\|\cdot\|_X$ (here $X = (L^2(\Omega))^3$), not $\|\cdot\|_{V^\ast}$. To compose equation (4) with $\mathcal{N}'[\hat{u}]$, the linearized nonlinearity must factor through a bounded linear map $L_X : V \to X$ (i.e., $\langle \mathcal{N}'[\hat{u}] u, v \rangle = (L_X u, \iota v)_X$) satisfying the $X$-norm bounds
  $$\|L_X \mathbf{u}\|_X \le \nu_2 \|\mathbf{u}\|_V, \qquad \|L_X \mathbf{u}_c\|_X \le \nu_3 \|\mathbf{u}_c\|_V,$$
  as in the cited references Nakao, Hashimoto, and Watanabe (2005) and Takayasu, Liu, and Oishi (2013). Assuming only the weaker $V^\ast$-norm bounds allows $\kappa = (\tau \nu_1 \nu_2 + \nu_3) C_{h,\mathcal{A}} < 1$ even when $\mathcal{A} - \mathcal{N}'[\hat{u}]$ fails to be invertible. In Section 4.2 (`manuscript.tex`, lines 745–793), the manuscript estimated $V^\ast$-norm bounds for $\nu_2$ and $\nu_3$ and used them in Section 5 ($\nu_2 = 0.2768$, $\nu_3 = 0.2916$).
- **Counterexample and repaired formalization**:
  - Counterexample: `Papers.arxiv_2101_03727.exists_nakao_dual_norm_hypothesis_counterexample` in `Papers/arxiv_2101_03727/NakaoInverseBound.lean` constructs an explicit real Hilbert-space instance with nontrivial $V_h, V_h^\perp$, compact injective embedding $\iota$, $\varepsilon = 1$, $C_{h,\mathcal{A}} = 1/4$, $\tau = 1$, $\nu_1 = 0$, and literal $V^\ast$-norm constants $\nu_2 = \nu_3 = 1$, giving $\kappa = 1/4 < 1$, while $\mathcal{A} - \mathcal{N}'[\hat{u}]$ has a nontrivial kernel and is not invertible.
  - Amended statements: `Papers.arxiv_2101_03727.nakao_inverse_norm_of_x_factorization` and `Papers.arxiv_2101_03727.nakao_inverse_norm_of_viscosity` in `Papers/arxiv_2101_03727/NakaoInverseBound.lean` state the $X$-factorized hypotheses $\|L_X u\|_X \le \nu_2 \|u\|_V$ and $\|L_X u_c\|_X \le \nu_3 \|u_c\|_V$, which are instantiated on the 3D Navier--Stokes linearization in `Papers.arxiv_2101_03727.ns_linearized_invertible_and_inverse_norm_le` (`Papers/arxiv_2101_03727/VerificationEstimates.lean`).

### 3. Section 4.2 ($\nu_2, \nu_3, K$ Bounds) and Impact on Section 5 Numerical Constants

- **Repaired Section 4.2 formulas**: To instantiate the repaired Theorem 3 in `Papers/arxiv_2101_03727/VerificationEstimates.lean`, the formalization repairs the Section 4.2 formulas (`manuscript.tex`, lines 766 and 790) from $V^\ast$-norm bounds to $L^2$-pivot bounds and includes the $1/\varepsilon$ viscosity scaling in $K$:
  - `nsNu2Bound`: $3 C_P \|\nabla \hat{\mathbf{u}}\|_\infty + \sqrt{3} \|\hat{\mathbf{u}}\|_\infty$ (replacing $3 C_P^2 \|\nabla \hat{\mathbf{u}}\|_\infty + \sqrt{3} C_P \|\hat{\mathbf{u}}\|_\infty$).
  - `nsNu3Bound`: $3 C_h \|\nabla \hat{\mathbf{u}}\|_\infty + \sqrt{3} \|\hat{\mathbf{u}}\|_\infty$ (replacing $(3 C_P \|\nabla \hat{\mathbf{u}}\|_\infty + \sqrt{3} \|\hat{\mathbf{u}}\|_\infty) C_h$).
  - `nsInverseNormBound`: $\|R\|_2 / \varepsilon$.
- **Impact on asymptotic rate and Section 5**: Under the repaired $L^2$-pivot bounds, $\nu_3$ has a constant $\sqrt{3}\|\hat{\mathbf{u}}\|_\infty$ term, so the asymptotic convergence rate of $\kappa$ is $O(h^r)$ rather than $O(h^{2r})$ (`manuscript.tex`, line 802). Moreover, `Papers.arxiv_2101_03727.one_le_matrixSpectralNorm2_nakaoMatrix` (`NakaoInverseBound.lean`) and `Papers.arxiv_2101_03727.one_div_le_nsInverseNormBound` (`VerificationEstimates.lean`) show that whenever $\kappa < 1$, $\|R\|_2 \ge 1$ and $K \ge 1/\varepsilon$. On the reported Section 5 mesh at $\varepsilon = 0.25$, `Papers.arxiv_2101_03727.section5_repaired_bounds_refutation` (`PerforatedCuboidExample.lean`) formally proves that the repaired formulas yield $\kappa > 1$, and that any mesh parameters at $\varepsilon = 0.25$ with $\kappa < 1$ satisfy $K \ge 4 > 2.2090$ and $K^2 G \delta > 1/2$ for the reported $\delta = 0.05743$ and $G = 0.9502$. Consequently, the specific numerical constants reported in Section 5 do not satisfy the repaired verification hypotheses on that mesh, whereas the abstract Section 4 existence theorem `Papers.arxiv_2101_03727.verified_stationary_ns_existence_uniqueness` holds whenever a sufficiently refined mesh (or adjusted problem parameters) satisfies $\kappa < 1$ and $K^2 G \delta \le 1/2$.

## Source & Attribution

- **Title**: *Computer-assisted proof for the stationary solution existence of the Navier-Stokes equation over 3D domains*
- **Author(s)**: Xuefeng Liu, Mitsuhiro T. Nakao, Shin'ichi Oishi
- **Copyright**: Copyright © 2021 Xuefeng Liu, Mitsuhiro T. Nakao, Shin'ichi Oishi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03727 (`arXiv:2101.03727v2`); DOI: https://doi.org/10.1016/j.cnsns.2021.106223
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All definitions, lemmas, and theorems in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside the namespace `Papers.arxiv_2101_03727`.

The formalization covers the mathematical framework and proofs of `manuscript.tex` (`arXiv:2101.03727v2`):

- **Variational Navier--Stokes setting & Girault--Raviart theorem (Section 2)**: The 3D solenoidal Hilbert space $\mathbf{V}(\Omega) = \{\mathbf{v} \in (H_0^1(\Omega))^3 \mid \mathrm{div}\,\mathbf{v} = 0\}$, the linear Stokes operator $\mathcal{A}$ and inverse $\Delta_s^{-1}$, the convective trilinear form, the nonlinear operator $\mathcal{F} = \mathcal{A} - \mathcal{N}$ and its Fréchet derivative $\mathcal{F}'[\hat{\mathbf{u}}]$, and the Girault--Raviart stationary existence and uniqueness theorem for small data ($N \|\mathbf{f}\|_{\mathbf{V}^\ast} / \varepsilon^2 < 1$).
- **Hilbert-space Newton--Kantorovich & Nakao inverse-norm theorems (Section 2.1)**: The Newton--Kantorovich existence, closed-ball uniqueness, and Newton-iteration convergence theorem on Hilbert dual spaces, its $(K, \delta, G)$ verification reduction, the $2 \times 2$ Nakao majorant matrix spectral norm calculus, and the sharp repaired Nakao Schur-complement inverse-norm theorem in block-operator, $X$-factorized, and viscosity-scaled forms (see `## Formalization Notes` for two statement discrepancies in Theorem 3 of the preprint).
- **Sub-problems a), b), and c) (Section 3)**:
  - *Sub-problem a)*: The $H(\mathrm{div}; \Omega)^3$ tensor flux space, the extended Prager--Synge hypercircle identity, and the *a priori* $H^1$ and Aubin--Nitsche $L^2$ error estimates ($C_h = \sqrt{\kappa_h^2 + C_{0,h}^2}$) for finite element approximations of the Stokes problem.
  - *Sub-problem b)*: Liu's guaranteed eigenvalue lower bound $\lambda_k \ge \lambda_{h,k} / (1 + C_{h,P_h}^2 \lambda_{h,k})$ for non-conforming discretizations, its Crouzeix--Raviart specialization ($C_{h,P_h} \le 0.3804\,h$), and the Stokes Poincaré relation $C_P(\Omega) = 1/\sqrt{\lambda_1}$.
  - *Sub-problem c)*: The Scott--Vogelius saddle-point equivalence, the range-adjoint subspace operator-norm equality ($\|T^{-1}\| = \|M\|$ when $\mathrm{range}(M^\ast) \subseteq \mathbf{V}_h$), and the generalized matrix eigenvalue characterization $M^T A M x = \lambda A x$.
- **Quantitative bounds, end-to-end verification, and 3D example (Sections 4–5)**: Explicit upper bounds for $\nu_1, \nu_2, \nu_3, K$, the residual bound $\delta$, Plum's 3D $L^4$ Sobolev inequality and the spectral Lipschitz bound $G = \frac{4\sqrt{6}}{3} \lambda_1^{-1/4}$, the end-to-end stationary Navier--Stokes existence and uniqueness theorem, the non-convex perforated 3D cuboid domain $\Omega_{\mathrm{ex}} = ((0,1)^2 \setminus [0.25, 0.5]^2) \times (0, 0.5)$, the VFEM barycentric 3-simplex monomial integral identity, the Remark 10 comparison with Girault--Raviart's theorem, and the formal refutation of the Section 5.3 coarse-mesh constants under the repaired Section 4.2 bounds. In Section 5.3, finite element matrix assemblies and floating-point/interval linear algebra routines executed externally in MATLAB/INTLAB/FEniCS are represented through their verified operator, projection, eigenvalue, and norm hypotheses.

## Module Map

- `Papers/arxiv_2101_03727/SolenoidalNavierStokes.lean`: 3D $L^2$, $(H_0^1(\Omega))^3$, and solenoidal $\mathbf{V}(\Omega)$ Hilbert spaces, compact embeddings, and the linear Stokes operators $\mathcal{A}$ and $\Delta_s^{-1}$.
- `Papers/arxiv_2101_03727/PlumAndGiraultRaviart.lean`: Plum's sharp 3D $L^4$ Sobolev inequality, nonlinear Navier--Stokes operators, Fréchet differentiability, the spectral Lipschitz constant $G = \frac{4\sqrt{6}}{3}\lambda_1^{-1/4}$, and the Girault--Raviart existence and uniqueness theorem.
- `Papers/arxiv_2101_03727/NewtonKantorovich.lean`: Hilbert-space dual Newton--Kantorovich verification theorem, $(K, \delta, G)$ reduction, and an $\ell^2(\mathbb{N})$ nonlinear instantiation.
- `Papers/arxiv_2101_03727/NakaoInverseBound.lean`: $2 \times 2$ Nakao majorant matrix spectral norm formula, repaired Schur-complement inverse-norm theorems, an $\ell^2(\mathbb{N})$ witness, and counterexamples to the unscaled/dual-norm statement discrepancies in Theorem 3.
- `Papers/arxiv_2101_03727/EigenvalueAndSubspaceNorm.lean`: Liu's guaranteed eigenvalue lower bound for non-conforming discretizations, Crouzeix--Raviart specialization, range-adjoint subspace operator-norm equality, and generalized matrix eigenvalue norm formula.
- `Papers/arxiv_2101_03727/StokesPragerSynge.lean`: $H(\mathrm{div}; \Omega)^3$ weak divergence integration by parts, extended Prager--Synge hypercircle theorem, *a priori* $H^1$ and Aubin--Nitsche $L^2$ error bounds, and the Stokes eigenvalue–Poincaré relation.
- `Papers/arxiv_2101_03727/VerificationEstimates.lean`: Scott--Vogelius saddle-point equivalence, explicit repaired bounds for $\nu_1, \nu_2, \nu_3, K, \delta$, the $1/\varepsilon$ lower bound on `nsInverseNormBound`, and the end-to-end stationary Navier--Stokes existence and uniqueness theorem.
- `Papers/arxiv_2101_03727/PerforatedCuboidExample.lean`: Non-convex 3D perforated cuboid domain, Zhang barycentric refinement count, exact VFEM 3-simplex monomial integral identity, Remark 10 comparison between Girault--Raviart and Newton--Kantorovich verification criteria, and refutation of the Section 5.3 coarse-mesh constants under the repaired Section 4.2 bounds.
