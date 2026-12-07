# Approximate Solution of the Cauchy Problem for a First-Order Integrodifferential Equation with Solution Derivative Memory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2111.05121v1` (`2021-11-09`) by Petr N. Vabishchevich (*P.N. Vabishchevich*). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s or custom axioms.

## Formalization Notes

The main numbered theorems of `arXiv:2111.05121v1` (`2021-11-09`) — Theorem 1 (`(2.6)`), Theorem 2 (`(3.9)`), and Theorem 3 (`(4.3)`) — hold as stated. Three auxiliary displayed formulas in the compiled preprint (`atxiv.tex` before `\end{document}`) contain typographical discrepancies relative to the surrounding derivations (alongside minor inline notation slips: `\|u\|_D = (u, v)_D^{1/2}` with `v` in place of `u` in Section 2, `\sum_{1=1}^{m}` in place of `\sum_{i=1}^{m}` below `(3.12)`, and `\|\bm v_0\||^2_{\bm A}` below `(3.14)`). Each item below cites the exact location in `arXiv:2111.05121v1`, explains the discrepancy, links the compiling finite-dimensional Hilbert-space counterexample in `Papers/arxiv_2111_05121/ErrataWitnesses.lean`, and identifies the amended theorem proved in the formalization.

---

### 1. Interchanged Coefficients $\gamma_1$ and $\gamma_2$ in Equation `(2.8)` (and `(3.15)`)

- **Source location**: `arXiv:2111.05121v1`, Section 2, equations `(2.7)`–`(2.8)` (`atxiv.tex`, lines 171–182), referenced again in Section 3 below equation `(3.15)` (lines 340–344).
- **Note**: For the separated kernel decomposition
  $$k(t) \to \gamma_1 + \gamma_2 \delta(t) + k(t), \quad \gamma_1 > 0, \quad \gamma_2 > 0,$$
  equation `(2.8)` writes the operator and right-hand-side transition as
  $$B \to B + \gamma_1 C, \quad A \to A + \gamma_2 C, \quad f(t) \to f(t) + \gamma_2 C u_0.$$
  Substituting $\gamma_1 + \gamma_2 \delta(t)$ into the derivative-memory term $\int_0^t k_{\mathrm{new}}(t-s)\, C u'(s)\,ds$ produces $\gamma_1 C(u(t) - u_0) + \gamma_2 C u'(t)$ because the constant term $\gamma_1$ integrates $C u'(s)$ to $\gamma_1 C u(t) - \gamma_1 C u_0$, whereas the Dirac mass $\gamma_2 \delta(t)$ evaluates $C u'(t)$. Consequently, $\gamma_2$ shifts $B$ and $\gamma_1$ shifts $A$ and $f$:
  $$B \to B + \gamma_2 C, \quad A \to A + \gamma_1 C, \quad f(t) \to f(t) + \gamma_1 C u_0.$$
- **Counterexamples**: `Papers.arxiv_2111_05121.localShiftSwapped_witness_valid_and_refutes`, `Papers.arxiv_2111_05121.not_forall_finDim_localShift_swapped_coeffs`, and `Papers.arxiv_2111_05121.exists_counterexample_generalizedExpSum_swapped_coeffs` in `Papers/arxiv_2111_05121/ErrataWitnesses.lean` instantiate $H = \mathbb{R}$, $A = B = C = I$, $\gamma_1 = 2 > 0$, $\gamma_2 = 1 > 0$, $u_0 = 1$ (both for $k = 0$, $f = 0$, $u(t) = \frac{2}{3} + \frac{1}{3} e^{-3t/2}$ and for a positive 1-mode exponential kernel $k(t) = e^{-t}$), verifying all standing assumptions `(2.3)` and `(2.7)` while showing that $u$ satisfies the `(2.7)` memory problem and the repaired transition yet violates `(2.1)` under the swapped transition `(2.8)`.
- **Amended statements**: `Papers.arxiv_2111_05121.isDerivativeMemorySolOn_localShift_measure_iff`, `Papers.arxiv_2111_05121.isDerivativeMemorySol_localShift_measure_iff`, and `Papers.arxiv_2111_05121.deformedNorm_sq_le_of_localShift_measure` in `Papers/arxiv_2111_05121/ContinuousStability.lean`; `Papers.arxiv_2111_05121.generalizedExpSumSolOn_iff_shifted` and `Papers.arxiv_2111_05121.generalizedExpSumSolOn_energy_le` in `Papers/arxiv_2111_05121/LocalTransformation.lean`.

---

### 2. Omitted Exponent `2` on $\|f(s)\|_{B^{-1}}$ in Equation `(3.14)`

- **Source location**: `arXiv:2111.05121v1`, Section 3, equation `(3.14)` (`atxiv.tex`, line 330).
- **Note**: After establishing the pointwise Young estimate $(\bm{f}, d\bm{v}/dt) \le (B\,dv/dt, dv/dt) + \frac{1}{4}(B^{-1} f, f)$ on line 326, equation `(3.14)` writes
  $$\|\bm{v}(t)\|_{\bm{A}}^2 \le \|\bm{v}_0\|_{\bm{A}}^2 + \frac{1}{2} \int_0^t \|f(s)\|_{B^{-1}}\,ds,$$
  omitting the exponent `2` on $\|f(s)\|_{B^{-1}}$ (whereas Theorem 1 `(2.6)` and Theorem 2 `(3.9)`, which line 337 deduces from `(3.14)`, carry the squared norm $\|f(s)\|_{B^{-1}}^2 = (B^{-1} f(s), f(s))$).
- **Counterexamples**: `Papers.arxiv_2111_05121.vectorEnergyUnsquared_witness_valid_and_refutes` and `Papers.arxiv_2111_05121.not_forall_finDim_vectorEnergy_missing_sq` in `Papers/arxiv_2111_05121/ErrataWitnesses.lean` set $H = \mathbb{R}$, $A = B = C = I$, $m = 1$, $a_1 = b_1 = 1$, $u_0 = 0$, $v(t) = 10 t$, $v_1(t) = 10(1 - e^{-t})$, and $f(t) = 10(2 + t - e^{-t})$ at $t = 1$, where $\|\bm{v}(1)\|_{\bm{A}}^2 \ge 100$ while $\|\bm{v}_0\|_{\bm{A}}^2 + \frac{1}{2} \int_0^1 \|f(s)\|_{B^{-1}}\,ds \le 15$.
- **Amended statements**: `Papers.arxiv_2111_05121.vectorCauchySolOn_energy_le` and `Papers.arxiv_2111_05121.vectorCauchySol_energy_le` in `Papers/arxiv_2111_05121/LocalTransformation.lean`.

---

### 3. Unweighted Initial Norm and Summand Index in Equation `(4.8)`

- **Source location**: `arXiv:2111.05121v1`, Section 4, equation `(4.8)` (`atxiv.tex`, line 432; see also lines 404 and 408 inside the proof of Theorem 3).
- **Note**: Rewriting the vector stability estimate `(4.3)` of Theorem 3 in component form for `(4.5)`–`(4.7)`, equation `(4.8)` prints
  $$\|y^{n+1}\|_A^2 + \sum_{i=1}^m a_i \|y_i^{n+1}\|_C^2 \le \|u_0\|^2 + \frac{1}{2} \sum_{k=0}^n \tau \|f^{n+\sigma}\|_{B^{-1}}^2,$$
  writing the unweighted norm $\|u_0\|^2$ in place of $\|u_0\|_A^2$ and the outer time index $f^{n+\sigma}$ inside the $k$-sum in place of $f^{k+\sigma}$ (whereas Theorem 3 `(4.3)` writes $\|u_0\|_A^2 + \frac{1}{2} \sum_{k=0}^n \tau \|f^{k+\sigma}\|_{B^{-1}}^2$). Similarly, the intermediate single-step display at lines 404 and 408 inside the proof of Theorem 3 prints $f^{k+\sigma}$ at step $n$ in place of $f^{n+\sigma}$.
- **Counterexamples**:
  1. *Unweighted $\|u_0\|^2$ (with $f \equiv 0$)*: `Papers.arxiv_2111_05121.schemeUnweightedInit_witness_valid_and_refutes` (on $H = \mathbb{R}$ with $A = 10 I$, $B = C = I$, $m = 1$, $a_1 = b_1 = 1$, $\sigma = 1$, $\tau = 1/100$, $u_0 = 1$, $f \equiv 0$, $n = 0$) and `Papers.arxiv_2111_05121.exists_counterexample_dirichletLaplacian2D_unweighted_init` (on the 2D finite-difference grid space $H = L_2(\omega)$ with the five-point Dirichlet Laplacian $A$ for $h_1 = h_2 = 1/3$) in `Papers/arxiv_2111_05121/ErrataWitnesses.lean`.
  2. *Summand index $f^{n+\sigma}$ (with $A = I$ and $u_0 = 0$)*: `Papers.arxiv_2111_05121.schemeWrongIndex_witness_valid_and_refutes` and `Papers.arxiv_2111_05121.not_forall_finDim_scheme_wrong_forcing_idx` in `Papers/arxiv_2111_05121/ErrataWitnesses.lean` ($H = \mathbb{R}$, $A = B = C = I$, $m = 1$, $a_1 = b_1 = 1$, $\sigma = 1$, $\tau = 1$, $u_0 = 0$, $f^{0+\sigma} = 1$, $f^{1+\sigma} = 0$ at $n = 1$, giving $y^2 = 1/5$ so LHS $= 1/25 > 0$ while the misprinted RHS is $0$; see also `oneStepWrongIndex_witness_valid_and_refutes` for line 408).
- **Amended statements**: `Papers.arxiv_2111_05121.deformedNorm_sq_add_sum_le_of_isComponentTwoLevelScheme` and `Papers.arxiv_2111_05121.blockOpA_deformedNorm_sq_sub_le` in `Papers/arxiv_2111_05121/DifferenceSchemes.lean`.

## Source & Attribution

- **Title**: *Approximate solution of the Cauchy problem for a first-order integrodifferential equation with solution derivative memory*
- **Author**: Petr N. Vabishchevich (*P.N. Vabishchevich*, Nuclear Safety Institute, Russian Academy of Sciences; North-Caucasus Center for Mathematical Research, North-Caucasus Federal University)
- **Copyright**: Copyright © 2021 Petr N. Vabishchevich, retained under the license below.
- **Source**: https://arxiv.org/abs/2111.05121 (`arXiv:2111.05121v1`, submitted `2021-11-09`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2111_05121/` (and `Papers/arxiv_2111_05121.lean`) together with `README.md` constitute an AI-generated formalization and mathematical adaptation of the source preprint `arXiv:2111.05121v1` into Lean 4. No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope

This formalization covers the analytical and numerical theory of Sections 2–5 of `arXiv:2111.05121v1`:

1. **General Hilbert-Space Generality (Sections 2–4)**: Although the preprint formulates its operator Cauchy problems in a real finite-dimensional Hilbert space $H$, the formalization establishes Theorem 1 (continuous Volterra stability), the exponential-sum local system equivalences, Theorem 2 (local/block-vector stability), truncation order bounds ($O(\tau)$ for $\sigma \in (0, 1]$ and $O(\tau^2)$ for Crank–Nicolson $\sigma = 1/2$), Theorem 3 (unconditional discrete stability for $\sigma \ge 1/2$), and constructive decoupled unique solvability on arbitrary complete real inner product spaces $H$ without finite-dimensionality restrictions.
2. **Two-Dimensional Model Problem and Rational Approximations (Section 5)**: Formalizes the homogeneous Dirichlet initial-boundary value problem on the unit square $\Omega = (0, 1)^2$, the weighted discrete $L_2(\omega)$ Hilbert space and five-point finite-difference Dirichlet Laplacian $A$ (proving $O(h_1^2 + h_2^2)$ spatial consistency and exact DST-I spectral coercivity), the exponentially-tempered fractional kernel $k(t) = \Gamma(1-\alpha)^{-1} t^{-\alpha} e^{-\delta t}$ (Halanay positivity and exact Laplace transform $K(s) = (s + \delta)^{\alpha - 1}$), the correspondence between rational Laplace approximations $\tilde{K}(s) = \sum_{i=1}^m a_i / (b_i + s)$ and exponential-sum kernels, the 10-mode parameter table for $\alpha \in \{0.25, 0.5, 0.75\}$, the discrete $L_2$ and $L_\infty$ discrepancy norms, and joint non-vacuous instantiation on the $N_1 = N_2 = 64$ ($3969$-interior-node) grid.
3. **Out-of-Scope Empirical Visualizations**: Floating-point numerical plots generated via external Python/`baryrat` scripts (Figures 1–7 in Section 5) are empirical illustrations outside the scope of formal proof; all underlying mathematical definitions, Table 1 rational coefficients, error functionals, and theoretical stability/consistency properties are formalized.
4. **Statement Discrepancies**: Three displayed formulas in `arXiv:2111.05121v1` — equations `(2.8)`, `(3.14)`, and `(4.8)` — contain minor typographical slips relative to the paper's derivations and main theorems (`(2.6)`, `(3.9)`, and `(4.3)`). Each is documented in `## Formalization Notes` with compiling finite-dimensional Hilbert-space counterexamples in `ErrataWitnesses.lean` and proved in its amended form.

## Section-to-Module Mapping

| Paper Section (`arXiv:2111.05121v1`) | Lean 4 Module | Key Formalized Results |
|:--- |:--- |:--- |
| Shared operators, systems & schemes (Sections 2–4) | `Papers.arxiv_2111_05121.Defs` | `IsCoerciveSelfAdjoint`, `inner_le_inner_add_quarter_deformedNorm_inv`, `IsDerivativeMemorySolOn`, `IsDerivativeMemorySol`, `expSumKernel`, `DirectSumSpace`, `IsLocalAuxSystem`, `IsLocalTransformedSystem`, `blockOpB`, `blockOpA`, `IsVectorCauchySol`, `sigmaWeight`, `IsVectorTwoLevelScheme`, `IsComponentTwoLevelScheme`, `decoupleChiAux`, `decoupleMu`, `decoupleChi` |
| Section 2: Problem formulation (eqs. `2.1`–`2.8`, Theorem 1) | `Papers.arxiv_2111_05121.ContinuousStability` | Halanay positive-type criteria (`integral_mul_kernel_nonneg_of_halanay`), Theorem 1 (`deformedNorm_sq_le_of_isDerivativeMemorySolOn`, `deformedNorm_sq_le_of_isDerivativeMemorySol`), amended constant-and-Dirac kernel shift reductions (`integral_dirac_add_withDensity_derivWithin_eq`, `isDerivativeMemorySolOn_localShift_measure_iff`, `deformedNorm_sq_le_of_localShift_measure`) |
| Section 3: Transformation to a local problem (eqs. `3.1`–`3.15`, Theorem 2) | `Papers.arxiv_2111_05121.LocalTransformation` | `expSumKernel_halanay`, variation-of-constants ODE equivalence (`isDerivativeMemorySolOn_iff_exists_isLocalAuxSystemOn`), symmetric & block-vector equivalences (`isLocalAuxSystemOn_iff_isLocalTransformedSystemOn`, `isVectorCauchySolOn_iff_isLocalTransformedSystemOn`), Theorem 2 & repaired `(3.14)` (`vectorCauchySolOn_energy_le`, `localTransformedSystemOn_energy_le`), generalized kernel `(3.15)` (`generalizedExpSumSolOn_energy_le`) |
| Section 4: Two-level difference schemes (eqs. `4.1`–`4.10`, Theorem 3) | `Papers.arxiv_2111_05121.DifferenceSchemes` | First-order and Crank–Nicolson $O(\tau^2)$ truncation bounds (`norm_vectorSchemeResidual_order1_le`, `norm_vectorSchemeResidual_crankNicolson_le`), Theorem 3 (`blockOpA_deformedNorm_sq_le_of_isVectorTwoLevelScheme`), componentwise equivalence & repaired `(4.8)` (`isComponentTwoLevelScheme_iff_isVectorTwoLevelScheme`, `deformedNorm_sq_add_sum_le_of_isComponentTwoLevelScheme`), explicit decoupling & unique solvability (`componentStepEq_iff_decoupledEq`, `existsUnique_isComponentTwoLevelScheme`, `existsUnique_isVectorTwoLevelScheme`) |
| Section 5: Numerical experiments (eqs. `5.1`–`5.3`, Table 1) | `Papers.arxiv_2111_05121.ModelProblem2D` | 2D IBVP (`IsModel2DIBVPSol`, `exists_model2DIBVP_witness`), discrete $L_2$ Laplacian consistency & coercivity (`modelGridLaplacian_consistency`, `isCoerciveSelfAdjoint_modelGridOps`), fractional kernel & Laplace transform (`isPositiveTypeKernel_fractionalKernel`, `laplaceTransformKernel_fractionalKernel`, `laplaceTransformKernel_expSumKernel`), Table 1 parameters (`table1_kernels_isPositiveType_and_shifted_coercive`), discrepancy norms (`gridErrorL2_le_gridErrorLinf_unitSquare`), $N_1 = N_2 = 64$ instantiations (`section5_model_problem_instantiation`, `section5_grid_trajectory_witness`) |
| Statement discrepancy counterexamples | `Papers.arxiv_2111_05121.ErrataWitnesses` | Compiling finite-dimensional Hilbert-space counterexamples for `(2.8)`, `(3.14)`, and `(4.8)` (`localShiftSwapped_witness_valid_and_refutes`, `vectorEnergyUnsquared_witness_valid_and_refutes`, `schemeUnweightedInit_witness_valid_and_refutes`, `schemeWrongIndex_witness_valid_and_refutes`, `exists_counterexample_dirichletLaplacian2D_unweighted_init`) |
| Top-level umbrella | `Papers.arxiv_2111_05121` | Re-exports all paper modules |

Reusable domain-general foundations developed for this formalization reside in `PaperLib.Analysis.IntegralEquation.PositiveTypeKernel` (positive-type causal Volterra kernels, Halanay's $C^2$ sufficiency criterion, Hilbert-space inner-product lifting, and fractional power-law Laplace transforms) and `PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D` (weighted discrete $L_2$ spaces and two-dimensional Kronecker-sum Dirichlet Laplacians).
