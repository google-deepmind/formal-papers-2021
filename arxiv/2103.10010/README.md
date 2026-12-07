# Hessian Initialization Strategies for $\ell$-BFGS Solving Non-linear Inverse Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Hari Om Aggrawal and Jan Modersitzki**, *"Hessian Initialization Strategies for $\ell$-BFGS Solving Non-linear Inverse Problems"* (`arXiv:2103.10010` / `arXiv:2103.10010v1`, submitted 2021-03-18).

## Formalization Notes

### Source & Attribution

- **Title**: *Hessian Initialization Strategies for L-BFGS Solving Non-linear Inverse Problems*
- **Author(s)**: Hari Om Aggrawal, Jan Modersitzki
- **Copyright**: Copyright © 2021 Hari Om Aggrawal, Jan Modersitzki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.10010 (`arXiv:2103.10010`, version `arXiv:2103.10010v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

Below we record three statement discrepancies encountered while formalizing Section 2 (`02-initmethods.tex`) of `arXiv:2103.10010v1`, together with compiling counterexamples on `EuclideanSpace ℝ (Fin 2)` satisfying the paper's standing assumptions and the corresponding sharp amended theorems proved in `Papers.arxiv_2103_10010`.

#### 1. Inverse-Rescaling Parameterization and Sign Hypothesis for `(Dz)` in Lemma 1 (``)

- **Source location**: `02-initmethods.tex`, Lemma 1 (``, lines 34–50; proof on lines 52–58), `arXiv:2103.10010v1`.
- **Note**: Given $p, z \in \mathbb{R}^n$ with $p^\top z \ne 0$ and $\tau_{\min} \in \mathbb{R}$, Lemma 1 defines
  $$\tau^{\mathrm{Dp}} := \max\{(p^\top z)/(p^\top p), \tau_{\min}\}, \qquad \tau^{\mathrm{Dz}} := \max\{(z^\top z)/(p^\top z), \tau_{\min}\}$$
  and states that both are optimal scaling parameters resulting from minimizing $\|\xi u - v\|$ subject to $\xi \ge \tau_{\min}$, with $(u, v) = (p, z)$ for `(Dp)` and $(u, v) = (z, p)$ for `(Dz)`.
  - For `(Dp)`, $\tau^{\mathrm{Dp}}$ is indeed the unique minimizer of $\xi \mapsto \|\xi p - z\|$ on $[\tau_{\min}, \infty)$ for all $p^\top z \ne 0$ and $\tau_{\min} \in \mathbb{R}$, and the magnitude inequality $|\tau^{\mathrm{Dp}}| \le |\tau^{\mathrm{Dz}}|$ also holds unconditionally for all $p^\top z \ne 0$ and $\tau_{\min} \in \mathbb{R}$.
  - For `(Dz)`, however, minimizing $\xi \mapsto \|\xi z - p\|$ directly over $\xi \ge \tau_{\min}$ yields the inverse ratio $\max\{(p^\top z)/(z^\top z), \tau_{\min}\}$ rather than $\tau^{\mathrm{Dz}}$. As noted in the proof (`"For (Dz): the result follows from rescaling"`), `(Dz)` comes from reparameterizing $\tau p - z = 0$ as $p - \tau^{-1} z = 0$ ($\xi = \tau^{-1}$): the unconstrained minimizer of $\xi \mapsto \|\xi z - p\|$ is $\xi^* = (p^\top z)/(z^\top z)$, whose reciprocal $(\xi^*)^{-1} = (z^\top z)/(p^\top z)$ is then clamped to $[\tau_{\min}, \infty)$. Moreover, if one minimizes the rescaled residual $\tau \mapsto \|\tau^{-1} z - p\|$ directly over $\tau \ge \tau_{\min}$ ($\tau > 0$), $\tau^{\mathrm{Dz}}$ is the unique minimizer when $p^\top z > 0$ and $\tau_{\min} > 0$, whereas when $p^\top z < 0$ and $\tau_{\min} > 0$, $\tau \mapsto \|\tau^{-1} z - p\|$ strictly approaches $\|p\|$ from above as $\tau \to +\infty$ and attains no minimum on $[\tau_{\min}, \infty)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2103_10010.exists_not_argmin_literal_smul_tauDz` (`Papers/arxiv_2103_10010/ScalingFactors.lean`): on `EuclideanSpace ℝ (Fin 2)` with $p = (1, 0)$, $z = (2, 0)$ ($p^\top z = 2 > 0$, corresponding to $A = 0$ and $y = z$), and $\tau_{\min} = 1/4 > 0$, the unique minimizer of $\xi \mapsto \|\xi z - p\|$ on $[1/4, \infty)$ is $1/2$, while $\tau^{\mathrm{Dz}} = 2 \ne 1/2$.
  - `Papers.arxiv_2103_10010.exists_no_min_inv_smul_of_inner_neg` (`Papers/arxiv_2103_10010/ScalingFactors.lean`): on `EuclideanSpace ℝ (Fin 2)` with $p = (1, 0)$, $z = (-3, 4)$ ($p^\top z = -3 \ne 0$, realized with SPD $A = 10 I_2$ and $y = (7, 4)$ satisfying $p^\top y = 7 > 0$), and $\tau_{\min} = 10^{-6}$, $\tau^{\mathrm{Dz}} = 10^{-6}$ does not minimize $\tau \mapsto \|\tau^{-1} z - p\|$ on $[10^{-6}, \infty)$.
- **Amended Lean statements**:
  - `Papers.arxiv_2103_10010.isLeast_norm_smul_sub_tauDp`, `Papers.arxiv_2103_10010.norm_smul_sub_le_tauDp_iff`, and `Papers.arxiv_2103_10010.abs_tauDp_le_abs_tauDz` (unconditional under $p^\top z \ne 0$, $\tau_{\min} \in \mathbb{R}$).
  - `Papers.arxiv_2103_10010.isLeast_norm_smul_sub_inv_tauDzUnconstrained` (unconstrained inverse least squares under $p^\top z \ne 0$) and `Papers.arxiv_2103_10010.isLeast_norm_inv_smul_sub_tauDz_of_pos` / `Papers.arxiv_2103_10010.norm_inv_smul_sub_le_tauDz_iff` (constrained minimization of $\tau \mapsto \|\tau^{-1} z - p\|$ on $[\tau_{\min}, \infty)$ under $p^\top z > 0$ and $\tau_{\min} > 0$).

#### 2. Order of Geometric-Mean Averaging and $\tau_{\min}$-Safeguarding in Equation (8) (``)

- **Source location**: `02-initmethods.tex`, Equation (8) (``, line 83), `arXiv:2103.10010v1`.
- **Note**: Equation (8) writes
  $$\tau^{\mathrm{GM}} = \max\{(\tau^{\mathrm{Dp}} \tau^{\mathrm{Dz}})^{1/2}, \tau_{\min}\} = \max\{(\|z\|^2 / \|p\|^2)^{1/2}, \tau_{\min}\},$$
  referencing $\tau^{\mathrm{Dp}}$ and $\tau^{\mathrm{Dz}}$ from Lemma 1. While the unconstrained ordinary least squares ratios $\hat{\tau}^{\mathrm{Dp}} = (p^\top z)/\|p\|^2$ and $\hat{\tau}^{\mathrm{Dz}} = \|z\|^2/(p^\top z)$ satisfy $(\hat{\tau}^{\mathrm{Dp}} \hat{\tau}^{\mathrm{Dz}})^{1/2} = (\|z\|^2 / \|p\|^2)^{1/2}$, the Lemma 1 parameters $\tau^{\mathrm{Dp}}$ and $\tau^{\mathrm{Dz}}$ are already clamped via $\max\{\cdot, \tau_{\min}\}$. Whenever $p^\top z > 0$ and $\hat{\tau}^{\mathrm{Dp}} < \tau_{\min} < \hat{\tau}^{\mathrm{Dz}}$, clamping $\tau^{\mathrm{Dp}}$ up to $\tau_{\min}$ before taking the geometric mean makes $\max\{(\tau^{\mathrm{Dp}} \tau^{\mathrm{Dz}})^{1/2}, \tau_{\min}\}$ strictly larger than $\max\{(\|z\|^2 / \|p\|^2)^{1/2}, \tau_{\min}\}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2103_10010.erratum_eq_gm_clamped_ne_closed_form` (`Papers/arxiv_2103_10010/Algorithms.lean`) and `Papers.arxiv_2103_10010.tauGMFromClamped_ne_tauGM_finTwo` (`Papers/arxiv_2103_10010/ScalingFactors.lean`): on `EuclideanSpace ℝ (Fin 2)` with symmetric positive-semidefinite regularizer Hessian $A = \mathrm{diag}(0, 1)$ ($\mu_{\min}(A) = 0$), default tolerance $\varepsilon = 10^{-6}$, $\tau_{\min} = \varepsilon - \mu_{\min}(A) = \varepsilon = 10^{-6}$, $p = (49 \cdot 10^6, 0)$, $y = (36, 48)$, and $z = y - A p = (36, 48)$ (so $p^\top y = p^\top z > 0$), one has
    $$\max\{(\tau^{\mathrm{Dp}} \tau^{\mathrm{Dz}})^{1/2}, \tau_{\min}\} = \frac{10}{7} \cdot 10^{-6} \ne \frac{60}{49} \cdot 10^{-6} = \max\{(\|z\|^2 / \|p\|^2)^{1/2}, \tau_{\min}\}.$$
- **Amended Lean statements**:
  - `Papers.arxiv_2103_10010.max_sqrt_tauUnconstrained_mul_eq_tauGM`: replacing the clamped factors inside the product by the unconstrained OLS factors $\hat{\tau}^{\mathrm{Dp}}, \hat{\tau}^{\mathrm{Dz}}$ makes the identity hold for all $p^\top z \ne 0$ and $\tau_{\min} \in \mathbb{R}$.
  - `Papers.arxiv_2103_10010.tauGMFromClamped_eq_tauGM_iff`: for $p^\top z > 0$, the clamped-product expression and closed-form norm-ratio expression coincide if and only if $\tau_{\min} \le (p^\top z)/\|p\|^2$ or $\|z\|^2/(p^\top z) \le \tau_{\min}$.

#### 3. Positive-Curvature Sign Condition for $\tau^{\mathrm{GM}} \le |\tau^{\mathrm{Dz}}|$ (``)

- **Source location**: `02-initmethods.tex`, line 85 (immediately following ``), `arXiv:2103.10010v1`.
- **Note**: Immediately after Equation (8), the text states $|\tau^{\mathrm{Dp}}| \le \tau^{\mathrm{GM}} \le |\tau^{\mathrm{Dz}}|$ in the same setting ($p^\top z \ne 0$, $\tau_{\min} \in \mathbb{R}$) as Lemmas 1 and 2. Unlike $\hat{\tau}^{\mathrm{Dp}}$, $\hat{\tau}^{\mathrm{Du}}$, and $\hat{\tau}^{\mathrm{Dz}}$ — which all share the sign of $p^\top z$ so that $|\tau^{\mathrm{Dp}}| \le |\tau^{\mathrm{Du}}| \le |\tau^{\mathrm{Dz}}|$ holds for every $p^\top z \ne 0$ — the geometric mean ratio $\|z\|/\|p\|$ is always positive. When $p^\top z < 0$ (which can occur even when $A_k$ is symmetric positive definite and the strict BFGS curvature condition $p^\top y > 0$ holds, whenever $p^\top A_k p > p^\top y$) and $|\tau_{\min}| < \|z\|/\|p\|$, $\tau^{\mathrm{Dz}}$ is clamped above $-\|z\|/\|p\|$ so that $|\tau^{\mathrm{Dz}}| < \|z\|/\|p\| = \tau^{\mathrm{GM}}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2103_10010.erratum_eq_gm_upper_bound_counterexample` (`Papers/arxiv_2103_10010/Algorithms.lean`) and `Papers.arxiv_2103_10010.tauGM_gt_abs_tauDz_finTwo` (`Papers/arxiv_2103_10010/ScalingFactors.lean`): on `EuclideanSpace ℝ (Fin 2)` with symmetric positive-definite regularizer Hessian $A = (4 + 10^{-6}) I_2$, tolerance $\varepsilon = 10^{-6}$, $p = (1, 0)$, $y = (1 + 10^{-6}, 4)$ (satisfying strict BFGS curvature $p^\top y = 1 + 10^{-6} > 0$), and $z = y - A p = (-3, 4)$ ($p^\top z = -3 \ne 0$), one has $\tau^{\mathrm{GM}} = 5$, whereas $|\tau^{\mathrm{Dz}}| = 4 < 5$ under the exact eigenvalue threshold $\tau_{\min} = \varepsilon - \mu_{\min}(A) = -4$ and $|\tau^{\mathrm{Dz}}| = 10^{-6} < 5$ under the practical threshold $\tau_{\min} = \varepsilon = 10^{-6}$.
- **Amended Lean statements**:
  - `Papers.arxiv_2103_10010.abs_tauDp_le_tauGM`: the lower inequality $|\tau^{\mathrm{Dp}}| \le \tau^{\mathrm{GM}}$ holds unconditionally for all $p^\top z \ne 0$ and $\tau_{\min} \in \mathbb{R}$.
  - `Papers.arxiv_2103_10010.tauGM_le_abs_tauDz_of_inner_pos`: under $p^\top z > 0$, the full ordering $0 < \tau^{\mathrm{Dp}} \le \tau^{\mathrm{GM}} \le \tau^{\mathrm{GM}}_{\mathrm{clamped}} \le \tau^{\mathrm{Dz}}$ (and hence $|\tau^{\mathrm{Dp}}| \le \tau^{\mathrm{GM}} \le |\tau^{\mathrm{Dz}}|$) holds for all $\tau_{\min} \in \mathbb{R}$.
  - `Papers.arxiv_2103_10010.tauGM_le_abs_tauDz_iff`: for $p^\top z \ne 0$, $\tau^{\mathrm{GM}} \le |\tau^{\mathrm{Dz}}|$ holds if and only if $p^\top z > 0 \lor \|z\|/\|p\| \le |\tau_{\min}|$.

## Source & Attribution

- **Title**: *Hessian Initialization Strategies for L-BFGS Solving Non-linear Inverse Problems*
- **Author(s)**: Hari Om Aggrawal, Jan Modersitzki
- **Copyright**: Copyright © 2021 Hari Om Aggrawal, Jan Modersitzki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.10010 (`arXiv:2103.10010`, version `arXiv:2103.10010v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, and theorems live under `namespace Papers.arxiv_2103_10010` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no open-conjecture hypotheses.

- **Formalized mathematical content**: All equations, variational characterizations, scaling-factor lemmas, spectral positive-definiteness guarantees, search-direction monotonicity and collinearity properties, $\ell$-BFGS and Hessian initialization algorithms (with curvature-skip safeguards and Armijo backtracking line search), the strictly convex regularized quadratic inverse-problem model ($J(x) = \frac{1}{2}(x - c)^\top (D + \alpha R)(x - c)$ with $D_{ii} = \exp(-i)$ and the 1D Dirichlet Laplacian $R$), and the data-fidelity Hessian eigenvalue-bracketing property from Sections 1–4 (`01-introduction.tex`, `02-initmethods.tex`, `03-experiments.tex`, `04-conclusion.tex`).
- **Empirical numerical experiments outside theorem scope**: The numerical iteration-count tables, wall-clock timings, and real-world 2D/3D medical image registration empirical benchmarks reported in Section 3 (`table_quadPrb.tex`, `table_imgReg.tex`, and Section 3.2) are empirical solver benchmarks rather than mathematical theorem claims.

## Section-to-Module Mapping

| Paper Section / Label | Lean Module | Highlighted Declarations |
|:--- |:--- |:--- |
| Sec. 1 (`01-introduction.tex`), Composite Objective, Secant Equations (`eq:secant`), Weighted Frobenius Inverse BFGS Update (`eq:recurrence`), $\ell$-BFGS Recursion (`eq:lBFGSrecurrence`), Oren–Luenberger Scaling (`eq:LSyp`) | `Papers/arxiv_2103_10010/QuasiNewton.lean` | `compositeObj`, `hessianMatrix`, `hessianMatrix_compositeObj`, `SatisfiesDirectSecant`, `SatisfiesInverseSecant`, `weightedFrobNormSq`, `bfgsInvStep`, `isLeast_weightedFrobNormSq_bfgsInvStep`, `weightedFrobNormSq_sub_le_iff_eq_bfgsInvStep`, `lbfgsMatrixRecurrence`, `orenLuenbergerLSy`, `orenLuenbergerLSp` |
| Sec. 2 (`02-initmethods.tex`), Regularizer-Equipped Initial Hessian (`eq:d2J`, `B0approx`), Modified Secant Equation (`eq:Bk0Secant`), Spectral SPD Threshold $\tau_{\min} = \varepsilon - \mu_{\min}(A_k)$ | `Papers/arxiv_2103_10010/QuasiNewton.lean` | `regInitHessian`, `modifiedSecantVec`, `satisfiesDirectSecant_regInitHessian_iff`, `spdThreshold`, `posDef_regInitHessian_iff`, `posDef_regInitHessian_of_ge_spdThreshold`, `posDef_regInitHessian_of_posSemidef` |
| Sec. 2 (`02-initmethods.tex`), Lemma 1 (`lem:ls`), Lemma 2 (`lem:tls`), Geometric Mean Regression (`eq:GM`) | `Papers/arxiv_2103_10010/ScalingFactors.lean` | `tauDp`, `tauDz`, `tlsLambda`, `tauDu`, `tauGM`, `tauGMFromClamped`, `isLeast_norm_smul_sub_tauDp`, `isLeast_norm_inv_smul_sub_tauDz_of_pos`, `abs_tauDp_le_abs_tauDz`, `tlsGramMatrix`, `isLeast_tls_unitSphere`, `tls_unitSphere_minimizer_ratio_eq`, `lemma_tls_bounds`, `tauGMFromClamped_eq_tauGM_iff`, `abs_tauDp_le_tauGM`, `tauGM_le_abs_tauDz_of_inner_pos`, `tauGM_le_abs_tauDz_iff` |
| Sec. 2 (`02-initmethods.tex`), Scaling Remarks, Algorithm 1 (`algo:lbfgs`), Algorithm 2 (`algo:Hinit`), & Sec. 3 (`03-experiments.tex`, line 41) Armijo Backtracking | `Papers/arxiv_2103_10010/Algorithms.lean` | `tauDpUnconstrained_zero_reg_eq_inv_orenLuenbergerLSp`, `tauDzUnconstrained_zero_reg_eq_inv_orenLuenbergerLSy`, `regInitSearchDir`, `norm_regInitSearchDir_strictAnti`, `regInitSearchDir_pos_collinear_iff_eigenvector`, `InitScheme`, `algoHInitHessian`, `posDef_algoHInitHessian_practical`, `posDef_algoHInitHessian_exact`, `LBFGSState`, `algoLBFGSIter`, `objective_algoLBFGSIter_armijo_lt_of_gradient_ne_zero`, `exists_algoLBFGS_finTwo_witness` |
| Sec. 3.1 (`03-experiments.tex`, `Sec:ImgDeBlur`) Quadratic Inverse Problem & Sec. 4 (`04-conclusion.tex`) Eigenvalue Estimates | `Papers/arxiv_2103_10010/QuadraticBenchmark.lean` | `quadDataFidelity`, `quadRegularizer`, `quadRegularizedObj`, `strictConvexOn_quadRegularizedObj`, `isMinOn_univ_quadRegularizedObj_iff_eq_center`, `modifiedSecantVec_quadRegularizedObj`, `tauAll_modifiedSecantVec_quadRegularizedObj_mem_spectrum`, `expDecayDataMatrix`, `dirichletLaplacianRegMatrix`, `exists_quadraticBenchmark_witness` |
| Umbrella Re-export | `Papers/arxiv_2103_10010.lean` | Re-exports all four modules above |
