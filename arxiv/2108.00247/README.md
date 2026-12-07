# Fourier Orthogonal Series on a Paraboloid (`arXiv:2108.00247v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yuan Xu, *Fourier orthogonal series on a paraboloid*
(`arXiv:2108.00247v1`, 2021), developing orthogonal polynomial subspaces, differential equations,
reproducing and Cesàro `(C, δ)` summability kernels, generalized translation and pseudo-convolution
operators, and uniform/$L^p$ Cesàro convergence on the parabolic biangle, the paraboloid surface
$\mathbb{V}_0^{d+1}$, and the solid paraboloid $\mathbb{V}^{d+1}$.

## Formalization Notes

The notes below record statement-level normalization, parameter-domain, and kernel-symmetry
discrepancies encountered while formalizing Yuan Xu, *Fourier orthogonal series on a paraboloid*
(`arXiv:2108.00247v1`, 2021). Every discrepancy listed below is a local repairable statement
adjustment accompanied by a machine-checked witness proved from **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`); 100% of the downstream propositions, theorems, and corollaries in
the paper remain valid and are proved in full.

---

### 1. Unprimed $[0, 1]$ Beta Constants $c_{\alpha,\beta}$ Written in Place of $[-1, 1]$ Jacobi Constants $c'_{\alpha,\beta}$

- **Locations**:
  - `main.tex:312` (Section 2.1, normalization constant $\mathbf{d}_{a,b}$ on the parabolic biangle $\mathbb{U}$);
  - `main.tex:457` and `main.tex:474` (Section 2.2, Theorem 2.3 `(2.14)` and equation `(2.15)` for the corner kernels $\mathbf{K}_n(U_{a,b}; (1,1), x)$ and $\mathbf{K}_n^\delta(U_{a,b}; (1,1), x)$);
  - `main.tex:677`, `main.tex:721`, `main.tex:753`, and `main.tex:795` (Section 3.2, Theorem 3.3 `(3.8)`, index-raising identity `(3.11)`, Corollary 3.4, and Definition 3.5 for $\mathsf{T}_{\beta,\gamma}$);
  - `main.tex:1227`, `main.tex:1290`, and `main.tex:1335` (Section 4.2, Theorem 4.3 `(4.11)`, Corollary 4.4, and Definition 4.5 for $\mathbf{T}_{\beta,\gamma,\mu}$).
- **Convention in `main.tex:204–215`**:
  Section 1 defines two normalization constants:
  $$c_{\alpha,\beta} = \left(\int_0^1 t^\alpha (1 - t)^\beta\,\mathrm{d}t\right)^{-1} = \frac{\Gamma(\alpha + \beta + 2)}{\Gamma(\alpha + 1)\Gamma(\beta + 1)}, \qquad c'_{\alpha,\beta} = 2^{-\alpha-\beta-1} c_{\alpha,\beta} = \left(\int_{-1}^1 (1 - t)^\alpha (1 + t)^\beta\,\mathrm{d}t\right)^{-1}.$$
- **Note**:
  In the displays listed above, integrals taken over $[-1, 1]$ against $w_{\alpha,\beta}(z) = (1 - z)^\alpha (1 + z)^\beta$ are multiplied by the unprimed $[0, 1]$ constant $c_{\alpha,\beta}$ instead of the $[-1, 1]$ constant $c'_{\alpha,\beta}$, introducing an extraneous factor of $2^{\alpha + \beta + 1}$ at $n = 0$ (where all probability-normalized reproducing and Cesàro kernels equal $1$, and translation operators preserve the constant function $1$). (In `main.tex:1292` inside Corollary 4.4, the Jacobi weight subscript is also printed as $w_{\gamma+\tau 1,\tau}$ in place of $w_{\gamma+\tau+1,\tau}$.)
- **Machine-Checked Discrepancy Witnesses (Standard Lean Axioms)**:
  - `Papers.arxiv_2108_00247.erratum_parabolicNormConst_unprimed_ne` (`SurfaceSummability.lean`): at $a = 0, b = 1$, using $c_{b-1/2, b-1/2}$ instead of $c'_{b-1/2, b-1/2}$ in $\mathbf{d}_{a,b}$ gives integral $4 \neq 1$.
  - `Papers.arxiv_2108_00247.erratum_parabolicSumKernel_corner_unprimed_ne` (`SurfaceSummability.lean`): at $a = 0, b = 0, \delta = 1, n = 0$, the unprimed prefactor $c_{1,0}$ in `(2.14)` and `(2.15)` gives $4 \neq 1$.
  - `Papers.arxiv_2108_00247.erratum_zonalDoubleIntegral_unprimed_ne` (`SurfaceSummability.lean`): at $m = 0, \lambda = 0, \sigma = 1$, `(3.11)` with $c_{0,0}$ evaluates to $2 \neq 1 = Z_0^0(t)$.
  - `Papers.arxiv_2108_00247.erratum_reprodV1_unprimed_const_ne` (`SurfaceKernels.lean`): at $d = 2, \beta = 1/2, \gamma = 0, n = 0$, `(3.8)` with $c_{0,0}$ evaluates to $2 \neq 1$.
  - `Papers.arxiv_2108_00247.erratum_rim_cor_unprimed_const_ne` (`SurfaceKernels.lean`): at $d = 2, \gamma = 0, n = 0$, Corollary 3.4 with unprimed $c_{\gamma + d/2, (d-2)/2} = c_{1, 0}$ evaluates to $4 \neq 1$.
  - `Papers.arxiv_2108_00247.erratum_surfaceTransOp_unprimed_const_ne` (`SurfaceSummability.lean`): at $d = 2, \beta = 1/2, \gamma = 0$, Definition 3.5 applied to $f \equiv 1$ with unprimed $c_{0,0}$ evaluates to $2 \neq 1$.
  - `Papers.arxiv_2108_00247.erratum_reprodSV1_unprimed_const_ne` (`SolidSummability.lean`): at $d = 2, \beta = 1, \gamma = 0, \mu = 1/2, n = 0$, `(4.11)` and Definition 4.5 with unprimed $c_{1,0}$, $c_1$, and $c_{1/2}$ evaluate to $2\pi \neq 1$.
  - `Papers.arxiv_2108_00247.erratum_cap_cor_unprimed_const_ne` (`SolidKernels.lean`): at $d = 2, \gamma = 0, \mu = 1/2, n = 0$, Corollary 4.4 with unprimed $c_{2,1}$ and $c_{1/2}$ evaluates to $8\pi \neq 1$.
- **Amended Formalization**:
  Formalized using `Polynomial.jacobiWeightNormConst` ($c'_{\alpha,\beta}$) in `ParabolicBiangle.parabolicNormConst`, `ParabolicBiangle.parabolicSumKernel_corner_eq`, `ParabolicBiangle.parabolicCesaroKernel_corner_eq`, `Polynomial.zonalGegenbauerPoly_eq_double_integral`, `Papers.arxiv_2108_00247.surfaceReprodKernel_eq_double_integral`, `Papers.arxiv_2108_00247.surfaceSumKernel_rim_neg_half_eq`, `Papers.arxiv_2108_00247.surfaceTransOp`, `Papers.arxiv_2108_00247.solidReprodKernel_pos_pos_eq`, `Papers.arxiv_2108_00247.solidSumKernel_cap_zero_pos_eq`, and `Papers.arxiv_2108_00247.solidTransOp`.

---

### 2. Gegenbauer Normalization Index $c_\mu$ Written in Place of $c_{\mu - 1/2}$ on $(1 - u^2)^{\mu - 1}\,\mathrm{d}u$

- **Locations**:
  - `main.tex:1227` and `main.tex:1235` (Section 4.2, Theorem 4.3 `(4.11)` and `(4.12)` for $\mu > 0$);
  - `main.tex:1290` (Section 4.2, Corollary 4.4 for $\mu > 0$);
  - `main.tex:1335` and `main.tex:1337` (Section 4.2, Definition 4.5 for $\mathbf{T}_{\beta,\gamma,\mu}$ when $\mu > 0$).
- **Note**:
  By `main.tex:563` (`(3.3)`), $c_\lambda = \left(\int_{-1}^1 (1 - t^2)^{\lambda - 1/2}\,\mathrm{d}t\right)^{-1}$. In Section 4.1 (`main.tex:1066` equation `(4.2)` and `main.tex:1072` equation `(4.3)`), integrals against $(1 - u^2)^{\mu - 1}\,\mathrm{d}u$ are normalized with $c_{\mu - 1/2}$, whereas Theorem 4.3 `(4.11)`–`(4.12)`, Corollary 4.4, and Definition 4.5 write $c_\mu$ against $(1 - u^2)^{\mu - 1}\,\mathrm{d}u$ (or $(1 - z_3^2)^{\mu - 1}\,\mathrm{d}z_3$).
- **Machine-Checked Discrepancy Witness (Standard Lean Axioms)**:
  - `Papers.arxiv_2108_00247.erratum_reprodSV2_gegenbauer_idx_ne` (`SolidKernels.lean`): at $d = 2, \beta = 0, \gamma = 0, \mu = 1/2, n = 0$, replacing `Polynomial.gegenbauerWeightConst (1 / 2 - 1 / 2)` ($c_0 = 1/\pi$) by `Polynomial.gegenbauerWeightConst (1 / 2)` ($c_{1/2} = 1/2$) in `(4.12)` yields $(1/2) \cdot \pi = \pi / 2 \neq 1 = \mathbf{P}_0(W_{0,0,1/2}; p, q)$.
- **Amended Formalization**:
  Formalized with `Polynomial.gegenbauerWeightConst (μ - 1 / 2)` in `Papers.arxiv_2108_00247.solidReprodKernel_pos_pos_eq`, `Papers.arxiv_2108_00247.solidReprodKernel_zero_pos_eq`, `Papers.arxiv_2108_00247.solidSumKernel_cap_zero_pos_eq`, and `Papers.arxiv_2108_00247.solidTransOp`.

---

### 3. Joint Radial Integrability Condition $\beta + \mu > -(d + 1)/2$ on the Solid Paraboloid

- **Locations**:
  - `main.tex:1076–1083` (Section 4.1, definition of $W_{\beta,\gamma,\mu}(x, t) = t^\beta (1 - t)^\gamma (t - \|x\|^2)^{\mu - 1/2}$ and normalization constant $\mathbf{b}_{\beta,\gamma,\mu}$);
  - `main.tex:1105–1118` (Section 4.1, Proposition 4.1).
- **Note**:
  Under the slice change of variables $x = \sqrt{t}\,y$ ($y \in \mathbb{B}^d$) in `main.tex:1092–1095` (following `(4.4)`),
  $$\int_{\mathbb{V}^{d+1}} W_{\beta,\gamma,\mu}(x, t)\,\mathrm{d}x\,\mathrm{d}t = \int_0^1 t^{\beta + \mu + (d - 1)/2} (1 - t)^\gamma\,\mathrm{d}t \int_{\mathbb{B}^d} (1 - \|y\|^2)^{\mu - 1/2}\,\mathrm{d}y.$$
  Assuming $\beta > -(d + 1)/2$, $\gamma > -1$, and $\mu > -1/2$ separately (as written at `main.tex:1076`) permits $-1/2 < \mu < 0$ with $\beta + \mu + (d - 1)/2 \le -1$, for which the $t$-integral on $(0, 1)$ diverges (and the argument of $\Gamma(\beta + \mu + (d + 1)/2)$ in $\mathbf{b}_{\beta,\gamma,\mu}$ at `main.tex:1082` is nonpositive).
- **Machine-Checked Discrepancy Witness (Standard Lean Axioms)**:
  - `Papers.arxiv_2108_00247.solidMarginalWeight_lintegral_eq_top_witness` (`SolidStructure.lean`): at $d = 2, \beta = -5/4 > -3/2, \mu = -3/8 > -1/2, \gamma = 0 > -1$, we have $\beta + \mu + (d - 1)/2 = -9/8 \le -1$ and $\int_{(0,1)} t^{\beta + \mu + (d - 1)/2} (1 - t)^\gamma\,\mathrm{d}t = +\infty$.
- **Amended Formalization**:
  `Papers.arxiv_2108_00247.paraboloidSolidMeasure`, `Papers.arxiv_2108_00247.solidOrthBasis`, and `Papers.arxiv_2108_00247.finrank_solidOrthSubmodule` impose the sharp integrability condition `-(((d : ℝ) + 1) / 2) < β + μ` together with `-1 < γ` and `-1 / 2 < μ`. When $\mu \ge 0$ (which holds throughout Sections 4.2 and 4.3), $\beta > -(d + 1)/2$ automatically implies $\beta + \mu > -(d + 1)/2$; convenience specializations `Papers.arxiv_2108_00247.solidOrthBasis_of_nonneg_mu` and `Papers.arxiv_2108_00247.finrank_solidOrthSubmodule_of_nonneg_mu` are provided under `0 ≤ μ` and `-(((d : ℝ) + 1) / 2) < β`.

---

### 4. Kernel Symmetry Hypothesis in Pseudo-Convolution $L^p$ ($p > 1$) and Uniform Bounds

- **Locations**:
  - `main.tex:947–964` (Section 3.3, Proposition 3.8 on $\mathbb{V}_0^{d+1}$);
  - `main.tex:1431–1442` (Section 4.3, Proposition 4.8 on $\mathbb{V}^{d+1}$).
- **Note**:
  In Definition 3.7 (`main.tex:933`), the surface pseudo-convolution is defined by integrating over the first variable:
  $$(f \ast_{\beta,\gamma} g)(y, s) = \mathsf{b}_{\beta,\gamma} \int_{\mathbb{V}_0^{d+1}} f(x, t)\,(\mathsf{T}_{\beta,\gamma} g)(x, t; y, s)\,\varpi_{\beta,\gamma}(t)\,\mathrm{d}\sigma(x, t),$$
  and analogously on $\mathbb{V}^{d+1}$ in Definition 4.7 (`main.tex:1418`). Proposition 3.6 (`(3.13)`) and Proposition 4.6 (`(4.14)`) bound the $L^1$ integral of $(\mathsf{T}_{\beta,\gamma} g)(x, t; y, s)$ with respect to $(y, s)$ uniformly in $(x, t)$. By Fubini's theorem, this suffices unconditionally for $p = 1$, giving $\|f \ast g\|_1 \le c\,\|f\|_1\,\|g\|_{1, U}$. For $1 < p \le \infty$ and for $C(\mathbb{V}_0^{d+1})$ / $C(\mathbb{V}^{d+1})$, however, Schur's test / Hölder's inequality in $(x, t)$ also requires a uniform $L^1$ bound with respect to $(x, t)$—which follows from Proposition 3.6 / Proposition 4.6 when $(\mathsf{T} g)(x, t; y, s) = (\mathsf{T} g)(y, s; x, t)$ (as holds for all reproducing and Cesàro kernels in `(3.17)` and `(4.16)`), but fails for general asymmetric $g \in L^1(U)$ whose singularity depends on the second variable $z_2 = s$ rather than symmetrically on $(t, s)$.
- **Machine-Checked Counterexample Witnesses (Standard Lean Axioms)**:
  - `Papers.arxiv_2108_00247.exists_asymmetric_surfacePseudoConv_unbounded` (`SurfaceTransBounds.lean`): at $d = 2, \beta = -1/2, \gamma = 0$, the measurable function $g((\sqrt{t}, t), z) = (1 - z_2)^{-3/4} \mathbf{1}_{z_2 < 1}$ has a finite constant slice $L^1(\mu_{0,0})$ norm $M > 0$ across all $t \in [0, 1]$, yet for $f \equiv 1 \in C(\mathbb{V}_0^3)$ the pseudo-convolution $1 \ast g$ is unbounded on $\mathbb{V}_0^3$ and belongs to neither $L^2(\mathbb{V}_0^3)$ nor $L^\infty(\mathbb{V}_0^3)$.
  - `Papers.arxiv_2108_00247.exists_asymmetric_solidPseudoConv_unbounded` (`SolidSummability.lean`): at $d = 2, \beta = 0, \gamma = 0, \mu = 1/2$, the same kernel $g((\sqrt{t}, t), z) = (1 - z_2)^{-3/4} \mathbf{1}_{z_2 < 1}$ has a finite constant slice $L^1(\mu_{0,1})$ norm $M > 0$ across all $t \in [0, 1]$, yet for $f \equiv 1 \in C(\mathbb{V}^3)$ the pseudo-convolution $1 \ast g$ is unbounded on $\mathbb{V}^3$ and fails to belong to $L^2(\mathbb{V}^3)$.
- **Amended Formalization**:
  - Unconditional $L^1$ bounds: `Papers.arxiv_2108_00247.surfacePseudoConv_l1_le` and `Papers.arxiv_2108_00247.solidPseudoConv_l1_le`.
  - Symmetric-kernel $L^p$ ($1 \le p \le \infty$) and uniform bounds: `Papers.arxiv_2108_00247.surfacePseudoConv_eLpNorm_le_of_symm`, `Papers.arxiv_2108_00247.surfacePseudoConv_uniform_le_of_symm`, `Papers.arxiv_2108_00247.solidPseudoConv_eLpNorm_le_of_symm`, and `Papers.arxiv_2108_00247.solidPseudoConv_uniform_le_of_symm`.
  - All reproducing and Cesàro kernels are symmetric (`Papers.arxiv_2108_00247.surfaceCesaroKernel_symm`, `Papers.arxiv_2108_00247.solidCesaroKernel_symm`), so Theorems 3.9, 3.10, 4.9, and 4.10 hold unconditionally as stated.

## Source & Attribution

- **Title**: *Fourier orthogonal series on a paraboloid*
- **Author(s)**: Yuan Xu
- **Copyright**: Copyright © 2021 Yuan Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.00247 (`arXiv:2108.00247v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Reusable Orthogonal-Polynomial Foundations (`PaperLib/Analysis/OrthogonalPolynomials/`)

| Module | Mathematical Contents |
|:--- |:--- |
| `ZonalGegenbauer.lean` | Jacobi/Beta and Gegenbauer probability constants (`Polynomial.jacobiBetaConst`, `Polynomial.jacobiWeightNormConst`, `Polynomial.gegenbauerWeightConst`), normalized Gegenbauer polynomials `Polynomial.zonalGegenbauerPoly`, index-raising double integral `Polynomial.zonalGegenbauerPoly_eq_double_integral` (`(3.11)`), boundary limit, and univariate Jacobi Cesàro kernels `Polynomial.jacobiCesaroKernel`. |
| `GasperJacobiPositivity.lean` | Reflection symmetry, Fejér Chebyshev `(C, 1)` positivity, symbolic `n = 1` threshold sharpness, Gasper's positivity theorem `Polynomial.gasper_jacobiCesaroKernel_nonneg`, and endpoint/ultraspherical/integral positivity corollaries. |
| `ParabolicBiangle/Basic.lean` | Parabolic biangle $\mathbb{U}$, probability measure `ParabolicBiangle.parabolicMeasure`, Koornwinder basis `ParabolicBiangle.parabolicBasisPoly` / `ParabolicBiangle.parabolicBasisFun`, orthogonality, span completeness, reproducing/partial-sum/Cesàro kernels, and curved-boundary zonal expansion. |
| `ParabolicBiangle/CornerKernel.lean` | Proof from standard Lean axioms of the univariate Jacobi integral formulas `ParabolicBiangle.parabolicSumKernel_corner_eq` (`(2.14)`, Theorem 2.3) and `ParabolicBiangle.parabolicCesaroKernel_corner_eq` (`(2.15)`). |
| `ParabolicBiangle/ProductTranslate.lean` | Explicit 4-variable Koornwinder–Schwartz product map `ParabolicBiangle.parabolicProductMap`, probability measure `ParabolicBiangle.parabolicProductMeasure`, generalized translation `ParabolicBiangle.parabolicTranslate`, base-case identities, and `b > a` sharpness witness `ParabolicBiangle.not_exists_probMeasure_product_zero_one`. |
| `ParabolicBiangle/Summability.lean` | Polynomial Cesàro convergence, `ParabolicBiangle.koornwinder_schwartz_parabolic_product` (Theorem 2.1), measure invariance and $L^p$ contraction (Lemma 2.2), parabolic convolution and Young's inequality, `ParabolicBiangle.castell_filbir_xu_parabolicCesaroKernel_corner_l1_bdd`, Theorem 2.4 (`ParabolicBiangle.parabolicCesaroMean_tendsto_uniform`, `ParabolicBiangle.parabolicCesaroMean_tendsto_eLpNorm`, `ParabolicBiangle.parabolicCesaroKernel_nonneg`), and Remark 2.1 (`ParabolicBiangle.parabolicCesaroMean_tendsto_corner`, `ParabolicBiangle.parabolicCesaroKernel_corner_nonneg`). |
| `UnitBall/Basic.lean` | Classical Jacobi weight and probability measure `UnitBallJacobi.ballJacobiMeasure` on the Euclidean unit ball $\mathbb{B}^d$, slice formulas, orthogonal polynomial subspaces `UnitBallJacobi.ballOrthogonalSubmodule`, dimension formulas, and parabolic ball lift `UnitBallJacobi.paraboloidBallLift`. |
| `UnitBallJacobi.lean` | Second-order PDE characterization `UnitBallJacobi.ballJacobiPolyDiffOp_eq_neg_eig` (`(4.1)`), unit-ball reproducing kernel `UnitBallJacobi.ballReprodKernel`, addition formula `UnitBallJacobi.ballReprodKernel_eq_integral` (`(4.2)`), and $\mu \to 0^+$ limit `UnitBallJacobi.ballReprodKernel_zero_eq` (`(4.3)`). |

### Paper Modules (`Papers/arxiv_2108_00247/`, root namespace `Papers.arxiv_2108_00247`)

| Module | Mathematical Contents |
|:--- |:--- |
| `IndexRaisingBound.lean` | Singular beta-type triple-integral estimate `Papers.arxiv_2108_00247.triple_integral_convex_comb_le` and `Papers.arxiv_2108_00247.setIntegral_triple_convex_comb_le` underlying the $L^1$ translation bounds on both the paraboloid surface and solid paraboloid. |
| `SurfaceCarriers.lean` | Paraboloid surface $\mathbb{V}_0^{d+1}$ (`Papers.arxiv_2108_00247.paraboloidSurface`), surface area/weight/normalization constants, raw and weighted probability measures (`Papers.arxiv_2108_00247.paraboloidSurfaceRawMeasure`, `Papers.arxiv_2108_00247.paraboloidSurfaceMeasure`), and spherical slice integration. |
| `SurfaceStructure.lean` | Stone–Weierstrass polynomial density, exact-degree orthogonal polynomial subspaces `Papers.arxiv_2108_00247.surfaceOrthSubmodule`, orthogonal basis `Papers.arxiv_2108_00247.surfaceOrthBasis` and dimension formula (Proposition 3.1), spherical Laplace–Beltrami operator, and surface differential equation at $\beta = -1/2$ with distinct eigenvalues across $m$ (Proposition 3.2). |
| `SurfaceKernels.lean` | Remark 3.1 non-eigenfunction witness, reproducing/partial-sum/Cesàro kernels and projection/Cesàro means, Theorem 3.3 (`(3.8)`–`(3.9)`), Corollary 3.4, Definitions 3.5 & 3.7 (`Papers.arxiv_2108_00247.surfaceTransOp`, `Papers.arxiv_2108_00247.surfacePseudoConv`), kernel bridges `(3.12)` and `(3.17)`, and normalization witnesses. |
| `SurfaceTransBounds.lean` | Uniform $L^1$ boundedness of `surfaceTransOp` (Proposition 3.6), $L^1$ and symmetric-kernel $L^p$/uniform bounds for `surfacePseudoConv` (Proposition 3.8), and asymmetric-kernel counterexample witness. |
| `SurfaceSummability.lean` | Top-rim uniform Cesàro convergence (Theorem 3.9), global positivity and uniform/$L^p$ Cesàro convergence (Theorem 3.10), joint parameter non-vacuity witness, exact-degree parabolic biangle subspace dimension `n + 1`, and Section 2–3 normalization witnesses. |
| `SolidCarriers.lean` | Solid paraboloid $\mathbb{V}^{d+1}$ (`Papers.arxiv_2108_00247.paraboloidSolid`), weights and normalization constants, probability measure `Papers.arxiv_2108_00247.paraboloidSolidMeasure`, and ball-slice integration. |
| `SolidStructure.lean` | Polynomial density, exact-degree orthogonal subspaces `Papers.arxiv_2108_00247.solidOrthSubmodule`, orthogonal basis `Papers.arxiv_2108_00247.solidOrthBasis`, dimension formula (Proposition 4.1), and marginal weight divergence witness when $\beta + \mu \le -(d+1)/2$. |
| `SolidPDE.lean` | Second-order PDE at $\beta = 0$ on `solidBasisPoly` and its smooth extension, non-eigenfunction counterexample in `solidOrthSubmodule` (Proposition 4.2, `(4.7)`), solid reproducing/partial-sum kernels, and orthogonal projections. |
| `SolidKernels.lean` | Solid Cesàro kernels/means, polynomial uniform convergence, Theorem 4.3 (`(4.11)`–`(4.12)` and $\mu \to 0^+$ limit `(4.3)`), Corollary 4.4, Definitions 4.5 & 4.7 (`Papers.arxiv_2108_00247.solidTransOp`, `Papers.arxiv_2108_00247.solidPseudoConv`), kernel bridges, and normalization witnesses. |
| `SolidTransBounds.lean` | Uniform $L^1$ boundedness of `solidTransOp` across all $\mu \ge 0$ and $\beta \ge -1/2$ regimes (Proposition 4.6). |
| `SolidSummability.lean` | $L^1$ and symmetric-kernel $L^p$/uniform bounds for `solidPseudoConv` (Proposition 4.8) with asymmetric counterexample witness, top-cap uniform Cesàro convergence (Theorem 4.9), global positivity and uniform/$L^p$ Cesàro convergence (Theorem 4.10), and joint non-vacuity witness. |

## TeX-to-Lean Theorem Map

### Section 2: Orthogonal Polynomials on the Parabolic Biangle (`main.tex:293–520`)

| Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Domain $\mathbb{U}$, weight $U_{a,b}$, probability measure (`L299–313`) | `ParabolicBiangle.parabolicBiangle`, `ParabolicBiangle.parabolicWeight`, `ParabolicBiangle.parabolicNormConst`, `ParabolicBiangle.parabolicMeasure`, `ParabolicBiangle.isProbabilityMeasure_parabolicMeasure` |
| Koornwinder basis $P_{m,n}^{a,b}$, orthogonality, $\dim \mathcal{V}_n(\mathbb{U}, U_{a,b}) = n+1$ (`L314–327`, `(2.4)`–`(2.5)`) | `ParabolicBiangle.parabolicBasisPoly`, `ParabolicBiangle.parabolicBasisFun`, `ParabolicBiangle.integral_parabolicBasisFun_mul`, `Papers.arxiv_2108_00247.parabolicOrthSubmodule`, `Papers.arxiv_2108_00247.parabolicOrthBasis`, `Papers.arxiv_2108_00247.finrank_parabolicOrthSubmodule` |
| Boundary expansion (`L356–367`) | `ParabolicBiangle.parabolicReprodKernel_boundary_left` |
| **Theorem 2.1** (`L332–354`, `(2.6)`–`(2.7)`) | `ParabolicBiangle.koornwinder_schwartz_parabolic_product`, `ParabolicBiangle.parabolicTranslate`, `ParabolicBiangle.parabolicProductMap`, `ParabolicBiangle.parabolicProductMeasure` |
| **Lemma 2.2** (`L380–392`, `(2.8)`) | `ParabolicBiangle.sSup_abs_parabolicTranslate_le`, `ParabolicBiangle.eLpNorm_parabolicTranslate_le`, `ParabolicBiangle.integral_parabolicTranslate_eq` |
| Parabolic convolution and Young's inequality (`L394–413`, `(2.12)`–`(2.13)`) | `ParabolicBiangle.parabolicConv`, `ParabolicBiangle.eLpNorm_parabolicConv_le`, `ParabolicBiangle.abs_parabolicConv_le`, `ParabolicBiangle.parabolicProj_eq_conv`, `ParabolicBiangle.parabolicCesaroMean_eq_conv` |
| **Theorem 2.3** & `(2.15)` (`L453–481`, `(2.14)`–`(2.15)`) | `ParabolicBiangle.parabolicSumKernel_corner_eq`, `ParabolicBiangle.parabolicCesaroKernel_corner_eq` |
| **Theorem 2.4** (`L483–491`) | `ParabolicBiangle.parabolicCesaroMean_tendsto_uniform`, `ParabolicBiangle.parabolicCesaroMean_tendsto_eLpNorm`, `ParabolicBiangle.parabolicCesaroMean_tendsto_lp`, `ParabolicBiangle.parabolicCesaroKernel_nonneg`, `ParabolicBiangle.parabolicCesaroMean_nonneg` |
| **Remark 2.1** (`L493–509`) | `ParabolicBiangle.castell_filbir_xu_parabolicCesaroKernel_corner_l1_bdd`, `ParabolicBiangle.parabolicCesaroMean_tendsto_corner`, `ParabolicBiangle.parabolicCesaroKernel_corner_nonneg` |

### Section 3: Orthogonal Series on the Paraboloid Surface (`main.tex:521–1024`)

| Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Surface $\mathbb{V}_0^{d+1}$, measure $\varpi_{\beta,\gamma}\,\mathrm{d}\sigma$, slice formula (`L526–582`) | `Papers.arxiv_2108_00247.paraboloidSurface`, `Papers.arxiv_2108_00247.paraboloidSurfaceMeasure`, `Papers.arxiv_2108_00247.isProbabilityMeasure_paraboloidSurfaceMeasure`, `Papers.arxiv_2108_00247.integral_paraboloidSurfaceRawMeasure_eq_toSphere`, `Papers.arxiv_2108_00247.integral_paraboloidSurfaceMeasure_eq` |
| **Proposition 3.1** (`L592–606`, `(3.4)`–`(3.5)`) | `Papers.arxiv_2108_00247.surfaceBasisFun`, `Papers.arxiv_2108_00247.integral_surfaceBasisFun_mul`, `Papers.arxiv_2108_00247.surfaceOrthBasis`, `Papers.arxiv_2108_00247.finrank_surfaceOrthSubmodule` |
| **Proposition 3.2** (`L626–634`, `(3.6)`) | `Papers.arxiv_2108_00247.surfaceParaboloidDiffOp`, `Papers.arxiv_2108_00247.surfaceEigenvalue`, `Papers.arxiv_2108_00247.surfaceBasis_pde`, `Papers.arxiv_2108_00247.surfaceBasisFun_pde_on_Ioo`, `Papers.arxiv_2108_00247.surfaceEigenvalue_ne_of_ne` |
| **Remark 3.1** (`L654–658`) | `Papers.arxiv_2108_00247.exists_mem_surfaceOrthSubmodule_not_eigenfunction` |
| **Theorem 3.3** (`L672–691`, `(3.8)`–`(3.9)`, `(3.11)`) | `Polynomial.zonalGegenbauerPoly_eq_double_integral`, `Papers.arxiv_2108_00247.surfaceReprodKernel_eq_double_integral`, `Papers.arxiv_2108_00247.surfaceReprodKernel_neg_half_eq` |
| **Corollary 3.4** (`L749–760`) | `Papers.arxiv_2108_00247.surfaceSumKernel_rim_neg_half_eq` |
| **Definition 3.5** & `(3.12)` (`L789–808`) | `Papers.arxiv_2108_00247.surfaceTransOp`, `Papers.arxiv_2108_00247.surfaceReprodKernel_eq_surfaceTransOp` |
| **Proposition 3.6** (`L811–819`, `(3.13)`) | `Papers.arxiv_2108_00247.surfaceTransOp_l1_bdd`, `Papers.arxiv_2108_00247.surfaceTransOp_raw_l1_bdd`, `Papers.arxiv_2108_00247.integral_abs_surfaceTransOp_neg_half_eq` |
| **Definition 3.7** (`L930–936`) | `Papers.arxiv_2108_00247.surfacePseudoConv` |
| **Proposition 3.8** & `(3.17)` (`L947–977`) | `Papers.arxiv_2108_00247.surfacePseudoConv_l1_le`, `Papers.arxiv_2108_00247.surfacePseudoConv_eLpNorm_le_of_symm`, `Papers.arxiv_2108_00247.surfacePseudoConv_uniform_le_of_symm`, `Papers.arxiv_2108_00247.surfaceProj_eq_surfacePseudoConv`, `Papers.arxiv_2108_00247.surfaceCesaroMean_eq_surfacePseudoConv` |
| **Theorem 3.9** (`L979–984`) | `Papers.arxiv_2108_00247.surfaceCesaroMean_tendsto_rim_uniform`, `Papers.arxiv_2108_00247.surfaceCesaroMean_tendsto_rim_sSup` |
| **Theorem 3.10** (`L997–1005`) | `Papers.arxiv_2108_00247.surfaceCesaroKernel_nonneg`, `Papers.arxiv_2108_00247.surfaceCesaroMean_nonneg`, `Papers.arxiv_2108_00247.surfaceCesaroKernel_l1_bdd`, `Papers.arxiv_2108_00247.surfaceCesaroMean_tendsto_uniform`, `Papers.arxiv_2108_00247.surfaceCesaroMean_tendsto_eLpNorm`, `Papers.arxiv_2108_00247.surfaceCesaroMean_joint_nonvacuity_witness` |

### Section 4: Orthogonal Series on the Solid Paraboloid (`main.tex:1025–1493`)

| Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Unit-ball preliminaries `(4.1)`–`(4.3)` (`L1030–1073`) | `UnitBallJacobi.ballJacobiMeasure`, `UnitBallJacobi.ballJacobiPolyDiffOp_eq_neg_eig`, `UnitBallJacobi.ballReprodKernel_eq_integral`, `UnitBallJacobi.ballReprodKernel_zero_eq` |
| Solid paraboloid $\mathbb{V}^{d+1}$, measure $W_{\beta,\gamma,\mu}\,\mathrm{d}x\,\mathrm{d}t$, `(4.4)` & slice formula (`L1074–1103`) | `Papers.arxiv_2108_00247.paraboloidSolid`, `Papers.arxiv_2108_00247.paraboloidSolidMeasure`, `Papers.arxiv_2108_00247.isProbabilityMeasure_paraboloidSolidMeasure`, `Papers.arxiv_2108_00247.integral_paraboloidSolidMeasure_eq`, `Papers.arxiv_2108_00247.setIntegral_paraboloidSolid_eq_slice` |
| **Proposition 4.1** (`L1105–1118`, `(4.5)`–`(4.6)`) | `Papers.arxiv_2108_00247.solidBasisPoly`, `Papers.arxiv_2108_00247.solidBasisFun`, `Papers.arxiv_2108_00247.integral_solidBasisFun_mul`, `Papers.arxiv_2108_00247.solidOrthBasis`, `Papers.arxiv_2108_00247.solidOrthBasis_of_nonneg_mu`, `Papers.arxiv_2108_00247.finrank_solidOrthSubmodule`, `Papers.arxiv_2108_00247.finrank_solidOrthSubmodule_of_nonneg_mu` |
| **Proposition 4.2** (`L1148–1155`, `(4.7)`) | `Papers.arxiv_2108_00247.solidParaboloidPolyDiffOp`, `Papers.arxiv_2108_00247.solidParaboloidSmoothDiffOp`, `Papers.arxiv_2108_00247.solidEigenvalue`, `Papers.arxiv_2108_00247.solidBasis_pde`, `Papers.arxiv_2108_00247.solidBasisFun_smooth_pde`, `Papers.arxiv_2108_00247.solidEigenvalue_ne_of_ne`, `Papers.arxiv_2108_00247.exists_mem_solidOrthSubmodule_not_eigenfunction` |
| **Theorem 4.3** (`L1217–1242`, `(4.11)`–`(4.12)`) | `Papers.arxiv_2108_00247.solidReprodKernel_pos_pos_eq`, `Papers.arxiv_2108_00247.solidReprodKernel_pos_zero_eq`, `Papers.arxiv_2108_00247.solidReprodKernel_zero_pos_eq`, `Papers.arxiv_2108_00247.solidReprodKernel_zero_zero_eq`, `Papers.arxiv_2108_00247.tendsto_solidReprodKernel_pos_mu_zero`, `Papers.arxiv_2108_00247.tendsto_solidReprodKernel_zero_mu_zero` |
| **Corollary 4.4** (`L1285–1306`) | `Papers.arxiv_2108_00247.solidSumKernel_cap_zero_pos_eq`, `Papers.arxiv_2108_00247.solidSumKernel_cap_zero_zero_eq` |
| **Definition 4.5** & reproducing bridge (`L1323–1347`) | `Papers.arxiv_2108_00247.solidTransOp`, `Papers.arxiv_2108_00247.solidReprodKernel_eq_solidTransOp` |
| **Proposition 4.6** (`L1349–1356`, `(4.14)`) | `Papers.arxiv_2108_00247.solidTransOp_l1_bdd`, `Papers.arxiv_2108_00247.solidTransOp_raw_l1_bdd`, `Papers.arxiv_2108_00247.solidTransOp_zero_l1_le` |
| **Definition 4.7** (`L1415–1421`) | `Papers.arxiv_2108_00247.solidPseudoConv` |
| **Proposition 4.8** & kernel bridges (`L1431–1458`) | `Papers.arxiv_2108_00247.solidPseudoConv_l1_le`, `Papers.arxiv_2108_00247.solidPseudoConv_eLpNorm_le_of_symm`, `Papers.arxiv_2108_00247.solidPseudoConv_uniform_le_of_symm`, `Papers.arxiv_2108_00247.solidProj_eq_solidPseudoConv`, `Papers.arxiv_2108_00247.solidCesaroMean_eq_solidPseudoConv` |
| **Theorem 4.9** (`L1459–1464`) | `Papers.arxiv_2108_00247.solidCesaroMean_tendsto_cap_uniform`, `Papers.arxiv_2108_00247.solidCesaroMean_tendsto_cap_sSup` |
| **Theorem 4.10** (`L1476–1484`) | `Papers.arxiv_2108_00247.solidCesaroKernel_nonneg`, `Papers.arxiv_2108_00247.solidCesaroMean_nonneg`, `Papers.arxiv_2108_00247.solidCesaroKernel_l1_bdd`, `Papers.arxiv_2108_00247.solidCesaroMean_tendsto_uniform`, `Papers.arxiv_2108_00247.solidCesaroMean_tendsto_eLpNorm`, `Papers.arxiv_2108_00247.solidCesaroMean_joint_nonvacuity_witness` |

## Formalization Context

Four statement-level source discrepancies in `arXiv:2108.00247v1` are repaired and accompanied by
machine-checked counterexample witnesses under standard Lean axioms; all downstream propositions,
theorems, and corollaries hold unconditionally and are proved in full. Detailed documentation with
exact `main.tex` line citations is provided in `## Formalization Notes`:

1. **Unprimed $[0,1]$ Beta constants $c_{\alpha,\beta}$ printed in place of $[-1,1]$ Jacobi constants $c'_{\alpha,\beta} = 2^{-\alpha-\beta-1} c_{\alpha,\beta}$** (`main.tex:312, 457, 474, 677, 721, 753, 795, 1227, 1290, 1335`): repaired with `Polynomial.jacobiWeightNormConst`; literal discrepancy witnessed at $n = 0$ by `Papers.arxiv_2108_00247.erratum_parabolicNormConst_unprimed_ne`, `Papers.arxiv_2108_00247.erratum_parabolicSumKernel_corner_unprimed_ne`, `Papers.arxiv_2108_00247.erratum_zonalDoubleIntegral_unprimed_ne`, `Papers.arxiv_2108_00247.erratum_reprodV1_unprimed_const_ne`, `Papers.arxiv_2108_00247.erratum_rim_cor_unprimed_const_ne`, `Papers.arxiv_2108_00247.erratum_surfaceTransOp_unprimed_const_ne`, `Papers.arxiv_2108_00247.erratum_reprodSV1_unprimed_const_ne`, and `Papers.arxiv_2108_00247.erratum_cap_cor_unprimed_const_ne`.
2. **Shifted Gegenbauer constant $c_\mu$ printed in place of $c_{\mu - 1/2}$ on $(1 - u^2)^{\mu - 1}\,\mathrm{d}u$** (`main.tex:1235, 1337`): repaired with `Polynomial.gegenbauerWeightConst (μ - 1 / 2)`; witnessed at $n = 0$ by `Papers.arxiv_2108_00247.erratum_reprodSV2_gegenbauer_idx_ne`.
3. **Joint radial integrability condition $\beta + \mu > -(d+1)/2$ on the solid paraboloid** (`main.tex:1076, 1106`): separately requiring $\beta > -(d+1)/2$ and $\mu > -1/2$ allows $\beta + \mu + (d-1)/2 \le -1$, where the $t$-marginal weight $t^{\beta+\mu+(d-1)/2}(1-t)^\gamma$ diverges on $(0,1)$ (`Papers.arxiv_2108_00247.solidMarginalWeight_lintegral_eq_top_witness`). Repaired with `-((d + 1) / 2) < β + μ` in `Papers.arxiv_2108_00247.solidOrthBasis` and `Papers.arxiv_2108_00247.finrank_solidOrthSubmodule` (automatically satisfied whenever $\mu \ge 0$ in Sections 4.2–4.3 via `Papers.arxiv_2108_00247.solidOrthBasis_of_nonneg_mu`).
4. **Symmetry condition in pseudo-convolution $L^p$ ($p > 1$) and uniform bounds** (`main.tex:947–964` Proposition 3.8 and `main.tex:1431–1442` Proposition 4.8): $(f \ast g)(y, s)$ integrates over the first variable $(x, t)$, whereas Propositions 3.6 and 4.6 bound the $L^1$ integral over the second variable $(y, s)$; without symmetry of the translated kernel, $1 \ast g$ need not belong to $L^2$ or $L^\infty$ (`Papers.arxiv_2108_00247.exists_asymmetric_surfacePseudoConv_unbounded`, `Papers.arxiv_2108_00247.exists_asymmetric_solidPseudoConv_unbounded`). Repaired by proving the $p = 1$ bounds unconditionally and the $1 \le p \le \infty$ / uniform bounds for symmetric kernels (`Papers.arxiv_2108_00247.surfacePseudoConv_eLpNorm_le_of_symm`, `Papers.arxiv_2108_00247.solidPseudoConv_eLpNorm_le_of_symm`), which applies to all reproducing and Cesàro kernels used in Theorems 3.9, 3.10, 4.9, and 4.10.
