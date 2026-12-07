# Formalization of Pham & Hoyle (2021), *Reliability-based topology optimization under random-field material model* (`arXiv:2112.14802v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two notational discrepancies in displayed equations of the compiled LaTeX source `rbto.tex` of Trung Pham and Christopher Hoyle, *Reliability-based topology optimization under random-field material model*, `arXiv:2112.14802v1` (2021), together with the corresponding Lean counterexamples and amended formulations.

---

### 1. Two-Dimensional Separable Exponential Covariance Display (`rbto.tex`, lines 121–126, Eq. (7))

- **Source location**: `rbto.tex`, Section 3.2.1, lines 120–127 (`aligned` rows at lines 122–123; `arXiv:2112.14802v1`):
  ```latex
  K(\mathbf{s},\mathbf{t}) &= exp\left(\frac{-|s_1-t_1|}{l_1}\times\frac{-|s_2-t_2|}{l_2}\right) \\
  &=exp\left(-\frac{|s_1-t_1|}{l_1}\right)exp\left(-\frac{|s_2-t_2|}{l_2}\right)
  ```
- **Mathematical note**: Because $\exp(u)\exp(v) = \exp(u + v)$, the separable product of univariate exponential covariances on line 123 equals $\exp(-|s_1 - t_1|/l_1 - |s_2 - t_2|/l_2)$ rather than the single-exponential product of exponents written on line 122. On the first line, the two minus signs cancel whenever $s_1 \ne t_1$ and $s_2 \ne t_2$, yielding $\exp(|s_1 - t_1|\,|s_2 - t_2|/(l_1 l_2)) > 1$ for $l_1, l_2 > 0$. Since the diagonal entries equal $1$, any symmetric positive semidefinite covariance matrix must satisfy $K(\mathbf{s}, \mathbf{t}) \le 1$, so the literal expression on line 122 cannot be the covariance kernel of a real-valued random field.
- **Lean counterexample on standing benchmark parameters**: In `Papers/arxiv_2112_14802/KarhunenLoeve.lean`, `expCov2DLiteralLine1` models line 122 and `expCov2D` models line 123. For any $l_1, l_2 > 0$ — and specifically at the paper's benchmark correlation lengths $l_1 = l_2 = 3/5$ on the points $\mathbf{s} = (0, 0)$ and $\mathbf{t} = (1, 1)$ inside $[0, 60] \times [0, 20]$ — `expCov2DLiteralLine1_ne_expCov2D`, `not_posSemidef_expCov2DLiteralLine1`, and `expCov2DLiteralLine1_benchmark_discrepancy` prove that line 122 differs from line 123 and that its $2 \times 2$ evaluation matrix has negative quadratic form $2 - 2\exp(1/(l_1 l_2)) < 0$ at $(1, -1)$ (hence is not positive semidefinite).
- **Formalized statement**: `expCov2D` formalizes the separable product $\exp(-|s_1 - t_1|/l_1)\exp(-|s_2 - t_2|/l_2)$ on line 123 (equivalently $\exp(-|s_1 - t_1|/l_1 - |s_2 - t_2|/l_2)$, `expCov2D_eq_exp_sub`), and `posSemidef_expCov2D` proves finite-matrix positive semidefiniteness for all $l_1, l_2 > 0$.

---

### 2. Preliminary Performance Measure Approach Display (`rbto.tex`, lines 133–140, Eq. (8))

- **Source location**: `rbto.tex`, Section 3.2.2, lines 133–140 (`arXiv:2112.14802v1`):
  ```latex
  \min_{\boldsymbol{\rho}} && &V( \boldsymbol{\rho} ) = \boldsymbol{\nu}^T \boldsymbol{\rho} \\
  \text{s.t.} && &\text{\bf{K}}(\boldsymbol{\rho},y) \text{\bf{u}}(\boldsymbol{\rho},y) = \text{\bf{f}}, \\
  && &u^0_i - u_i( \boldsymbol{\rho},y) \geq 0, \; i = 1, 2\dots, m\\
  && &0 < \rho_{\text{min}} \leq \boldsymbol{\rho} \leq 1.
  ```
- **Mathematical note**: In the Reliability Index Approach (Eq. (2)), the random field $y(\omega, \mathbf{x})$ is bound inside the probability operator $P_i[u_i^0 - u_i(\boldsymbol{\rho}, y) < 0] \le P_i^0 = \Phi(-\beta_i)$. In the preliminary Performance Measure Approach display (Eq. (8)), $u_i^0 - u_i(\boldsymbol{\rho}, y) \ge 0$ is written before specifying how $y$ is quantified; the immediately following prose and equations (Eqs. (9)–(11), lines 142–167) clarify that $y$ is evaluated at the inverse-reliability Most Probable Point $\boldsymbol{\xi}_i^*$ minimizing $g_i(\boldsymbol{\rho}, \boldsymbol{\psi})$ on the sphere $\lVert\boldsymbol{\psi}\rVert = \beta_i$. Reading Eq. (8) literally as pointwise or almost-sure nonnegativity over the random field $y$ requires zero failure probability rather than target reliability $\Phi(\beta_i)$, forcing worst-case feasibility at the lower modulus endpoint $E \equiv a$ under the uniform material law.
- **Lean counterexample on standing benchmark parameters**: In `Papers/arxiv_2112_14802/InverseReliability.lean`, `IsLiteralRelia2Feasible` models the literal almost-sure reading of Eq. (8), while `IsRbtoPmaFeasible` models the inverse-reliability sphere formulation defined by Eq. (9). On the isotropic plane-stress mesh `planeStressTwoElemMesh` ($\nu = 0.3$) with SIMP exponent $p = 3$, $\rho_{\min} = 1/1000$, uniform Young's modulus bounds $(a, b) = (1, 3/2)$, two standard normal KL coordinates $\boldsymbol{\Psi} \sim \mathcal{N}(0, I_2)$, and benchmark reliability index $\beta = 2$, `literal_relia2_infeasible_of_pma_ria_feasible` and `literal_relia2_infeasible_planeStressTwoElemMesh` prove that $\boldsymbol{\rho} \equiv 1$ satisfies both `IsRbtoPmaFeasible` and `IsRbtoRiaFeasible` (with exact failure probability $\Phi(-2) > 0$), whereas `IsLiteralRelia2Feasible` has an empty feasible set across all densities $\boldsymbol{\rho}$.
- **Formalized statement**: `IsRbtoPmaFeasible` constrains the $\beta_i$-sphere minimum performance measure `0 ≤ pmaTargetVal (fun ψ ↦ dispLimitState M p (u0 i) (dofIdx i) f ρ (E_param ψ)) (β i)`, matching Eqs. (9)–(11), with exact affine RIA–PMA equivalence proved in `ria_iff_pma_affine` and exact SORA global-optimality equivalence proved in `isGlobalMin_rbtoPma_of_soraStationary`.

## Source & Attribution

- **Title**: *Reliability-based topology optimization under random-field material model*
- **Author(s)**: Trung Pham, Christopher Hoyle
- **Copyright**: Copyright © 2021 Trung Pham, Christopher Hoyle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.14802 (`arXiv:2112.14802v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical formulations, random-field and stochastic response surface theory, inverse-reliability optimization framework, qualitative monotonicity properties, and benchmark finite-element domains of Pham and Hoyle (`arXiv:2112.14802v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or external axioms.

### Covered Analytical Content

1. **Deterministic and Reliability-Based Continuum Topology Optimization (§3.1–§3.2, §5)**:
   - Solid Isotropic Material with Penalization (SIMP) effective modulus $E_i = \rho_i^p E_i^0$, strict penalization of intermediate densities $\rho_i \in (0, 1)$ for $p > 1$, and isotropic 2D plane-stress Voigt stiffness/compliance tensors with rotational invariance and positive-definiteness characterization ($E > 0$, $-1 < \nu < 1$).
   - Element-level Galerkin Voigt, coupled vector 2D plane-stress $Q_1$ (two displacement degrees of freedom per node with rigid-body-eliminating beam boundary conditions), and auxiliary scalar 2D bilinear $Q_1$ stiffness matrices assembled on `ElasticMesh`, global positive definiteness under density and modulus lower bounds, existence and uniqueness of equilibrium displacements solving $\mathbf{K}(\boldsymbol{\rho}, y)\mathbf{u}(\boldsymbol{\rho}, y) = \mathbf{f}$, and Loewner antitonicity and convexity of structural compliance.
   - Mesh-independent radial cone density filtering preserving admissible density bounds $[\rho_{\min}, 1]$ and total mesh volume under uniform element volumes and constant filter row sums.
   - Deterministic Topology Optimization (DTO) and Reliability Index Approach (RIA) RBTO formulations with target failure probabilities $P_i^0 = \Phi(-\beta_i)$, proving that optimal RBTO volume is nondecreasing in the target reliability index $\beta$ (§5, item 2) and nonincreasing in the uniform Young's modulus upper bound $b$ for single-load compliance/displacement constraints (§5, item 1).

2. **Karhunen–Loève Expansion and Separable Exponential Covariance (§3.2.1, §4)**:
   - Hilbert–Schmidt and pointwise Fredholm integral eigenvalue equations $\int_D K(x_1, x_2) e_i(x_2)\,d\mu(x_2) = \lambda_i e_i(x_1)$, eigenfunction orthogonality for distinct eigenvalues, and eigenvalue nonnegativity for positive covariance operators.
   - $M$-term truncated KL fields, the projection formula $\xi_i(\omega) = \lambda_i^{-1/2} \int_D (y(\omega, x) - \mathbb{E}[x]) e_i(x)\,d\mu(x)$, zero expectation $\mathbb{E}[\xi_i] = 0$, Kronecker-delta covariance $\mathbb{E}[\xi_i \xi_j] = \delta_{ij}$, Bessel mean-square truncation residual $\int_D K(x, x)\,d\mu - \sum_{i=1}^M \lambda_i$, and mutual independence of centered unit-covariance Gaussian KL coordinates.
   - 1D and 2D separable exponential covariance kernels $K(\mathbf{s}, \mathbf{t}) = \exp(-|s_1 - t_1|/l_1)\exp(-|s_2 - t_2|/l_2)$, finite-matrix positive semidefiniteness via Cauchy–Lorentz Fourier inversion and Hadamard products, Fubini tensor-product eigenpairs, and exact 1D transcendental cosine eigenpairs on $[-a, a]$.

3. **Stochastic Response Surface Method (§3.2.3)**:
   - Multidimensional probabilists' Hermite polynomials via the Rodrigues partial-derivative formula $H_p(\alpha_{i_1}, \dots, \alpha_{i_p}) = (-1)^p e^{\frac{1}{2}\boldsymbol{\alpha}^T\boldsymbol{\alpha}} \frac{\partial^p}{\partial \alpha_{i_1} \cdots \partial \alpha_{i_p}} e^{-\frac{1}{2}\boldsymbol{\alpha}^T\boldsymbol{\alpha}}$, exact factorization into univariate Hermite products, permutation invariance, and bijection between nonincreasing index tuples and fixed-degree multi-indices.
   - General $n$-variate total-degree $p$ Hermite chaos expansions of dimension $\binom{n+p}{p}$, closed-form mean $a_0$ and variance $\sum_{k \neq 0} a_k^2 \prod_j k_j!$ under $\mathcal{N}(0, I_n)$, and $L^2(\gamma^n)$ series convergence.
   - Explicit derivation of all 10 basis polynomials for $n = 2, p = 3$, unique solvability of nonsingular 10-point collocation systems and full-column-rank 17-point least-squares normal equations, an explicit 10-point unisolvent principal lattice, and a collinear sharpness counterexample.

4. **Inverse Reliability Analysis, SORA, and Isoprobabilistic Modulus Mapping (§3.2.2, §3.2.4, §5)**:
   - General inverse-CDF isoprobabilistic mapping $E(\mathbf{x}) = F^{-1}(\Phi(y(\omega, \mathbf{x})))$ and uniform specialization $E(\mathbf{x}) = a + (b - a)\Phi(y(\omega, \mathbf{x}))$, establishing strict physical bounds $E \in (a, b)$, exact pushforward to $\mathrm{Uniform}(a, b)$, mean $(a + b)/2$, variance $(b - a)^2/12$, exact failure probability $1/2$ ($\beta = 0$) in the spatially uniform specialization, and non-strict failure probability lower bound $\ge 1/2$ (with strict safety probability $\le$ strict failure probability) for general spatially varying symmetric centered random fields (§5, item 1).
   - Performance Measure Approach (PMA) minimization on the $\beta$-sphere $\{\boldsymbol{\psi} \mid \lVert\boldsymbol{\psi}\rVert = \beta\}$, closed-form Most Probable Point $\boldsymbol{\psi}^* = -(\beta / \lVert\nabla g\rVert)\nabla g$ and exact RIA–PMA equivalence for affine limit states under $\mathcal{N}(0, I_n)$, and an explicit smooth quadratic limit state illustrating first-order PMA vs. exact RIA tail divergence at $\beta = 2$ (§2, §5 item 3).
   - Sequential Optimization and Reliability Assessment (SORA) decoupled alternating subproblems and proof that every SORA stationary pair is a global minimizer of the double-loop PMA problem because the design densities $\boldsymbol{\rho}$ are purely deterministic (§3.2.2), with one-step convergence when a sphere point minimizes the modulus elementwise.

5. **Benchmark Domains and Joint Non-Vacuity (§4)**:
   - Exact benchmark parameter families ($\nu = 0.3$, $p = 3$, $r_{\min} = 1.5$, $l_1 = l_2 = 0.6$, $\rho_{\min} = 0.001$, $\beta \in \{2, 2.5, 3\}$, $(a, b) \in \{(1, 1.1), (1, 1.3), (1, 1.5), (1, 1.7)\}$, and mean DTO moduli $\{1.05, 1.15, 1.25, 1.35\}$).
   - MBB $120 \times 20$ full-mesh (simply supported) and $60 \times 20$ half-symmetry (symmetry + roller) coupled plane-stress $Q_1$ meshes with reflection preserving density bounds and volume fraction, and L-shaped $60 \times 60$ coupled plane-stress $Q_1$ mesh (top-edge clamped) with passive $30 \times 30$ void quadrant pinned to $\rho_{\min} = 0.001$ (yielding active element count $2700$ and achievable volume-fraction interval $[1/1000, 3001/4000]$).
   - Joint non-vacuity theorems instantiating SIMP plane-stress constitutive matrices, 2D exponential covariance matrices with nontrivial orthogonal Fredholm cosine modes, filtered densities, unique FE equilibrium, nonempty DTO and 12-case RBTO feasible sets, void-design infeasibility, and Section 5 monotonicity laws simultaneously on coupled vector 2D plane-stress $Q_1$ meshes (including `benchSmallQ1Mesh`, `mbbHalfQ1Mesh`, and `lShapeFullQ1Mesh`).

### Out-of-Scope Empirical Numerical Computations

Section 4 of `arXiv:2112.14802v1` reports numerical outputs produced in MATLAB using Svanberg's Method of Moving Asymptotes (MMA), the CODES Hybrid Mean Value (HMV) solver, and 50,000-trial Latin hypercube Monte Carlo simulations (Tables 1–6), and references external PDF figure files (`pics/*.pdf`) not included in the arXiv TeX archive. Those iterative solver trajectories and floating-point Monte Carlo tables are external numerical experiments and are not hardcoded as axioms or constants; instead, the exact underlying mathematical models, benchmark geometries, and analytical properties are formalized and proved.

## Section-to-Module Mapping

| Paper Section (`rbto.tex`) | Lean Module | Principal Declarations |
|:--- |:--- |:--- |
| §3.1 DTO, SIMP, density filter; §3.2 RBTO (RIA); §5 monotonicity trends | `Papers/arxiv_2112_14802/TopologyOpt.lean` | `simpModulus`, `ElasticMesh`, `planeStressTwoElemMesh`, `q1GridElasticMesh`, `assembledStiffness`, `equilibriumDisp`, `structuralCompliance`, `filteredDensity`, `IsDtoFeasible`, `IsRbtoRiaFeasible`, `optimalRbtoVolume_mono_reliability`, `optimalRbtoVolume_single_antitone_uniform_upper` |
| §4 Coupled vector 2D plane-stress `Q_1` element assembly, beam BCs & L-shape coercivity | `Papers/arxiv_2112_14802/PlaneStressQ1.lean` | `planeStressQ1StrainMatrix`, `planeStressQ1ElemStiffness`, `FreeGridDof`, `planeStressQ1GlobalElemStiffness`, `IsRigidGridEliminating`, `posDef_sum_planeStressQ1GlobalElemStiffness`, `planeStressQ1GridElasticMesh`, `mbbHalfFixed`, `mbbFullFixed`, `lShapeFixed`, `lShape60_unit_diag_le_four`, `lShape60_disp_sq_le_activeEnergy` |
| §3.2.1 Karhunen–Loève expansion & 2D exponential covariance; §4 Gaussian independence | `Papers/arxiv_2112_14802/KarhunenLoeve.lean` | `IsFredholmEigenpair`, `IsPointwiseFredholmEigenpair`, `klTruncatedField`, `klCoord`, `integral_klCoord_eq_zero`, `integral_klCoord_mul_klCoord_eq_kronecker`, `integral_integral_sq_sub_klTruncatedField`, `iIndepFun_klGaussianCoords`, `expCov1D`, `expCov2D`, `posSemidef_expCov2D`, `isPointwiseFredholmEigenpair_prod`, `intervalIntegral_expCov1D_mul_cos` |
| §3.2.3 Stochastic response surface method & Hermite chaos | `Papers/arxiv_2112_14802/HermiteSRS.lean` | `rodriguesHermite`, `multiHermite`, `rodriguesHermite_eq_multiHermite`, `hermiteSrs`, `integral_hermiteSrs`, `integral_sq_hermiteSrs_sub_mean`, `srsBasisN2P3`, `sum_srsBasisN2P3_eq_hermiteSrs`, `srsDesignMatrixN2P3`, `existsUnique_leastSquares_minimizer_seventeen`, `unisolventPtsN2P3`, `collinearPtsN2P3` |
| §3.2.2 Inverse reliability (PMA) & SORA; §3.2.4 isoprobabilistic Young's modulus; §5 DTO $P_f \ge 1/2$ & nonlinear tail behavior | `Papers/arxiv_2112_14802/InverseReliability.lean` | `youngsModulusIso`, `uniformYoungsModulus`, `hasLaw_uniformYoungsModulus`, `dto_failureProb_eq_one_half`, `dto_nonStrictFailureProb_ge_one_half_of_symm`, `mppSphere`, `pmaTargetVal`, `ria_iff_pma_affine`, `nonlinear_pma_feasible_ria_infeasible`, `IsRbtoPmaFeasible`, `IsSoraStationary`, `isGlobalMin_rbtoPma_of_soraStationary`, `sora_one_step_of_elementwise_min_modulus` |
| §4 Benchmark parameters, MBB ($120 \times 20$ / $60 \times 20$) & L-shaped ($60 \times 60$) domains, `3 × 3` joint non-vacuity | `Papers/arxiv_2112_14802/Benchmarks.lean` | `benchPoissonsRatio`, `benchReliabilityTargets`, `benchUniformBounds`, `benchDtoMeanModuli`, `benchSrsCollocationPts`, `MbbFullElem`, `MbbHalfElem`, `mbbHalfQ1Mesh`, `mbbFullQ1Mesh`, `lShapeFullQ1Mesh`, `mirrorMbbDensity`, `mbbFull_volumeFraction_mirrorMbbDensity`, `pinLShapeVoid`, `lShape_volumeFraction_pinLShapeVoid_max`, `benchmark_joint_nonvacuity`, `benchmark_unitQ1_numeric_nonvacuity` |
| §4–§5 Full-scale coupled plane-stress MBB ($60 \times 20$ / $120 \times 20$) & L-shaped ($60 \times 60$) non-vacuity and spatially varying KL DTO bound | `Papers/arxiv_2112_14802/BenchmarkNonVacuity.lean` | `benchmark_mbbHalf_nonvacuity`, `benchmark_lShape_nonvacuity` |
