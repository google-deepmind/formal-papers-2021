# Conformal Yamabe Solitons and $*$-Yamabe Solitons with Torse-Forming Potential Vector Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Conformal Yamabe soliton and $*$-Yamabe soliton with torse forming potential vector field* (`arXiv:2105.13885v1`).

## Source & Attribution

- **Title**: *Conformal Yamabe soliton and $*$-Yamabe soliton with torse forming potential vector field*
- **Author(s)**: Soumendu Roy, Santu Dey, Arindam Bhattacharyya
- **Copyright**: Copyright © 2021 Soumendu Roy, Santu Dey, Arindam Bhattacharyya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.13885 (`arXiv:2105.13885v1`); arXiv math.DG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, corollaries, concrete manifold calculations, witnesses, and counterexamples are proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom or external axioms.

- **Carrier generality**: Definitions and classification theorems are formalized on smooth finite-dimensional manifolds equipped with arbitrary smooth nondegenerate pseudo-Riemannian metrics (`ContMDiffNondegenerateMetric`), encompassing both Riemannian and indefinite signatures as stated in Definitions 1.1 and 1.2. The scalar non-dynamical field `p` is modeled as a spatial scalar function `p : M → ℝ` (with smooth `z`-dependent witnesses in Section 5 and [`SolitonWitnesses.lean`](Papers/arxiv_2105_13885/SolitonWitnesses.lean)).
- **Resolutions of source discrepancies**: Four statement discrepancies in `main.tex` are documented with Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes):
  1. Corrected curvature and Ricci tensor formulas for projective semi-symmetric connections when the generating $1$-form $\pi$ is not closed (`curvatureTensor_projSemiSymmetricConn`, `ricciTensor_projSemiSymmetricConn`), alongside the unconditional scalar curvature identity (`scalarCurvature_projSemiSymmetricConn`).
  2. Corrected index in the projective Lie-derivative formula used in Section 3.
  3. Forward implication direction for Theorems 3.1, 3.3, 3.5, 4.1 and Corollaries 3.2, 3.4, 3.6, 4.2 (the converse phrasing in the preprint is refuted on $\mathbb{R}^3 \setminus \{x = y = 0\}$ across Levi-Civita, $*$-Yamabe, semi-symmetric metric, and projective semi-symmetric connections, including all `(i)`–`(v)` specializations).
  4. Corrected concircular conformal Yamabe soliton witness $\tau = z^{-2}\partial_z$ on the Section 5 warped 3-manifold $M = \{(x,y,z) \in \mathbb{R}^3 \mid z \neq 0\}$, complementing the disproof of the preprint's constant-frame-coefficient field.

## Module & Section Mapping

| Source section | Mathematical content | Lean module | Main declarations |
| :--- | :--- | :--- | :--- |
| Section 1 ((1.4)–(1.7), Defs 1.1–1.2) | Conformal Yamabe solitons, $*$-Ricci tensor, $*$-scalar curvature, $*$-Yamabe solitons, gradient solitons, expanding/steady/shrinking types | [`SolitonsAndConnections.lean`](Papers/arxiv_2105_13885/SolitonsAndConnections.lean) | `IsConformalYamabeSoliton`, `IsConformalGradientYamabeSoliton`, `starRicciTensor`, `starScalarCurvature`, `IsStarYamabeSoliton`, `IsStarGradientYamabeSoliton`, `SolitonType`, `SolitonConstClassification` |
| Section 2 ((2.1)) | Torse-forming vector fields and concircular, concurrent, recurrent, parallel, and torqued specializations | [`SolitonsAndConnections.lean`](Papers/arxiv_2105_13885/SolitonsAndConnections.lean) | `IsTorseForming`, `IsConcircular`, `IsConcurrent`, `IsRecurrent`, `IsParallel`, `IsTorqued` |
| Section 2 ((2.2)–(2.4)) | Semi-symmetric metric connection $\bar{\nabla}$, smoothness, curvature tensor $\bar{R}$, Ricci tensor $\bar{S}$, scalar curvature $\bar{r}$ | [`SolitonsAndConnections.lean`](Papers/arxiv_2105_13885/SolitonsAndConnections.lean) | `semiSymmetricMetricConn`, `contMDiffCovariantDerivative_semiSymmetricMetricConn`, `ssmcTensorP`, `ssmcOpL`, `ssmcScalarA`, `curvatureTensor_semiSymmetricMetricConn`, `ricciTensor_semiSymmetricMetricConn`, `scalarCurvature_semiSymmetricMetricConn` |
| Section 2 ((2.5)–(2.7)) | Projective semi-symmetric connection $\tilde{\nabla}$, exact $\tilde{R}$ and $\tilde{S}$, scalar curvature $\tilde{r}$, counterexample for non-closed $\pi$ | [`SolitonsAndConnections.lean`](Papers/arxiv_2105_13885/SolitonsAndConnections.lean) | `projSemiSymmetricConn`, `contMDiffCovariantDerivative_projSemiSymmetricConn`, `projTheta`, `projOmega`, `projOmegaTrue`, `curvatureTensor_projSemiSymmetricConn`, `ricciTensor_projSemiSymmetricConn`, `scalarCurvature_projSemiSymmetricConn`, `projSemiSymmetric_transcribed_curvature_counterexample` |
| Section 3 (Thm 3.1, Cor 3.2) | Conformal Yamabe soliton classification for torse-forming fields under $\nabla$ | [`SolitonTheorems.lean`](Papers/arxiv_2105_13885/SolitonTheorems.lean) | `theorem_3_1`, `corollary_3_2_{concircular,concurrent,recurrent,parallel,torqued}` |
| Section 3 (Thm 3.3, Cor 3.4) | Conformal Yamabe soliton classification under semi-symmetric metric connection $\bar{\nabla}$ | [`SolitonTheorems.lean`](Papers/arxiv_2105_13885/SolitonTheorems.lean) | `theorem_3_3`, `corollary_3_4_{concircular,concurrent,recurrent,parallel,torqued}` |
| Section 3 (Thm 3.5, Cor 3.6) | Conformal Yamabe soliton classification under projective semi-symmetric connection $\tilde{\nabla}$ | [`SolitonTheorems.lean`](Papers/arxiv_2105_13885/SolitonTheorems.lean) | `theorem_3_5`, `corollary_3_6_{concircular,concurrent,recurrent,parallel,torqued}` |
| Section 4 (Thm 4.1, Cor 4.2) | $*$-Yamabe soliton classification for torse-forming fields under $\nabla$ | [`SolitonTheorems.lean`](Papers/arxiv_2105_13885/SolitonTheorems.lean) | `theorem_4_1`, `corollary_4_2_{concircular,concurrent,recurrent,parallel,torqued}` |
| Sections 3–4 converse note | Counterexamples to converse phrasing (for $\nabla$, $*$-Yamabe, $\bar{\nabla}$, $\tilde{\nabla}$, including concurrent `(ii)`) | [`SolitonTheorems.lean`](Papers/arxiv_2105_13885/SolitonTheorems.lean) | `puncturedZAxis3`, `conformal_and_star_yamabe_converse_counterexample`, `conformal_yamabe_converse_connections_counterexample`, `conformal_and_star_yamabe_concurrent_converse_counterexample` |
| Section 5 | Warped 3-manifold $M = \{z \neq 0\} \subset \mathbb{R}^3$, frame, Levi-Civita table, $R$, $S$, $r = -32/z^2$, Section 3/5 disproofs, true concircular witness | [`Example3D.lean`](Papers/arxiv_2105_13885/Example3D.lean) | `example3DOpen`, `example3DMetric`, `example3DFrame`, `example3DCov_frame_table`, `example3D_curvatureTensor_table`, `example3D_ricciTensor_diag`, `example3D_scalarCurvature`, `projSemiSymmetric_lieDeriv_typo_counterexample`, `example3D_torseForming_constant_coeff_false`, `example3D_section5_constant_p_false`, `example3D_concircular_soliton_witness` |
| Non-vacuity witnesses & bridges | Conformal gradient, $\bar{\nabla}$ / $\tilde{\nabla}$ non-concircular, nonzero-`φTensor` $*$-Yamabe, proper torqued, and Minkowski Lorentzian witnesses + `PaperLib` bridges | [`SolitonWitnesses.lean`](Papers/arxiv_2105_13885/SolitonWitnesses.lean) | `example3D_conformalGradient_witness`, `example3D_torseForming_e3`, `example3D_semiSymmetric_soliton_witness`, `example3D_projSemiSymmetric_soliton_witness`, `example3DPos_starYamabe_witness`, `example3DOpen_proper_torqued_witness`, `minkowski3_concurrent_soliton_witness`, `semiSymmetricMetricConn_ofRiemannianBundle`, `isConcircularVectorField_iff_isConcircular` |
| Umbrella re-export | Public entry point importing all modules | [`../arxiv-2105.13885.lean`](Papers/arxiv_2105_13885/) | `Papers.arxiv_2105_13885` |

## Formalization Notes

The notes below document mathematical discrepancies encountered in the compiled LaTeX source `main.tex` of Soumendu Roy, Santu Dey, and Arindam Bhattacharyya, *Conformal Yamabe soliton and $*$-Yamabe soliton with torse forming potential vector field* (`arXiv:2105.13885v1`), together with compiling Lean counterexamples on canonical carriers and repaired statements.

---

### 1. Projective semi-symmetric curvature and Ricci tensors ((2.5new)–(2.6))

- **Source location**: Section 2 (`main.tex`, lines 128–140), equations (2.5new) and (2.6).
- **Discrepancy**: For the projective semi-symmetric connection
  $$\tilde{\nabla}_X Y = \nabla_X Y + \psi(Y) X + \psi(X) Y + \mu(Y) X - \mu(X) Y, \qquad \psi = \frac{n-1}{2(n+1)}\pi,\quad \mu = \frac{1}{2}\pi,$$
  equations (2.5new) and (2.6) write
  $$\tilde{R}(X, Y)Z = R(X, Y)Z + \theta(X, Y)Z + \omega(X, Z)Y - \omega(Y, Z)X, \qquad \tilde{S}(Y, Z) = S(Y, Z) + \theta(Y, Z) - (n - 1)\omega(Y, Z),$$
  with $\theta(X, Y) = \frac{1}{2}[(\nabla_Y \pi)(X) - (\nabla_X \pi)(Y)]$ and $\omega(X, Y) = \frac{n-1}{2(n+1)}(\nabla_X \pi)(Y) + \frac{1}{2}(\nabla_Y \pi)(X) - \frac{n^2}{(n+1)^2}\pi(X)\pi(Y)$.

  Direct computation from (2.5) (which simplifies to $\tilde{\nabla}_X Y = \nabla_X Y + \frac{n}{n+1}\pi(Y) X - \frac{1}{n+1}\pi(X) Y$) instead gives
  $$\tilde{R}(u, v)w = R(u, v)w + \frac{1}{n+1}\bigl(g(\nabla_v \rho, u) - g(\nabla_u \rho, v)\bigr) w + \tilde{\omega}(u, w)v - \tilde{\omega}(v, w)u,$$
  $$\tilde{S}(v, w) = S(v, w) + \frac{1}{n+1}\bigl(g(\nabla_v \rho, w) - g(\nabla_w \rho, v)\bigr) - (n - 1)\tilde{\omega}(v, w),$$
  where $\tilde{\omega}(u, v) = \frac{n}{n+1}(\nabla_u \pi)(v) - \frac{n^2}{(n+1)^2}\pi(u)\pi(v)$. When $\pi$ is closed ($d\pi = 0$), both expressions coincide with (2.5new)–(2.6); when $d\pi \neq 0$, (2.5new) and (2.6) differ from the curvature and Ricci tensors of $\tilde{\nabla}$. By contrast, the scalar curvature trace formula (2.7) holds unconditionally because $\mathrm{Tr}_g(\theta) = 0$ and $\mathrm{Tr}_g(\omega) = \mathrm{Tr}_g(\tilde{\omega})$.
- **Lean counterexample**: `Papers.arxiv_2105_13885.projSemiSymmetric_transcribed_curvature_counterexample` in [`SolitonsAndConnections.lean`](Papers/arxiv_2105_13885/SolitonsAndConnections.lean) on flat $\mathbb{R}^3$ equipped with the non-closed $1$-form $\pi = y\,dx$ ($\rho(x, y, z) = (y, 0, 0)$).
- **Repaired statements**: `Papers.arxiv_2105_13885.curvatureTensor_projSemiSymmetricConn`, `ricciTensor_projSemiSymmetricConn`, and `scalarCurvature_projSemiSymmetricConn` in [`SolitonsAndConnections.lean`](Papers/arxiv_2105_13885/SolitonsAndConnections.lean).

---

### 2. Index typo in the projective Lie-derivative expansion ((3.13)–(3.14))

- **Source location**: Section 3 (`main.tex`, lines 239–240 and 246), equations (3.13) and (3.14) (along with the minor variable-case typo $g(x, \tau)$ for $g(X, \tau)$ in (3.7)–(3.8), lines 192 and 198).
- **Discrepancy**: Equations (3.13) and (3.14) write
  $$(\tilde{\pounds}_\tau g)(X, Y) = (\pounds_\tau g)(X, Y) + \frac{1}{n+1}\bigl[2n\pi(\tau)g(X, Y) - \pi(X)g(\tau, X) - \pi(Y)g(\tau, X)\bigr],$$
  repeating $g(\tau, X)$ in the middle bracketed term where $g(\tau, Y)$ is required by $g(\tilde{\nabla}_X \tau, Y) + g(X, \tilde{\nabla}_Y \tau)$. Equation (3.15) (lines 249–252) immediately afterwards uses the intended term $\pi(X)g(\tau, Y)$.
- **Lean counterexample**: `Papers.arxiv_2105_13885.projSemiSymmetric_lieDeriv_typo_counterexample` in [`Example3D.lean`](Papers/arxiv_2105_13885/Example3D.lean) on flat $\mathbb{R}^3$ at $(X, Y, \tau) = (e_1, e_2, e_2)$ with $\rho = e_1$.
- **Repaired computation**: Proved in corrected form inside `metricTrace_lieDerivMetric_projSemiSymmetric_torseForming` in [`SolitonTheorems.lean`](Papers/arxiv_2105_13885/SolitonTheorems.lean).

---

### 3. Implication direction in Theorems 3.1, 3.3, 3.5, 4.1 and Corollaries 3.2, 3.4, 3.6, 4.2

- **Source location**: Sections 3 and 4 (`main.tex`, lines 167–179, 214–226, 262–274, 294–306).
- **Discrepancy**: The statements of Theorems 3.1, 3.3, 3.5, and 4.1 and Corollaries 3.2, 3.4, 3.6, and 4.2 are phrased as converses ("Then the vector field $\tau$ is torse-forming [or concircular / concurrent / recurrent / parallel / torqued] if $\lambda = \dots$ is constant ..."), whereas the proofs assume that $\tau$ is torse-forming ((2.1)) and contract the soliton equation to deduce the expression for $\lambda$ and the expanding/steady/shrinking classification.

  The literal converse implication fails in general: any Killing vector field ($\pounds_\tau g = 0$) on a constant-scalar-curvature manifold can solve the conformal Yamabe soliton and $*$-Yamabe soliton equations with the matching constant value of $\lambda$ without being torse-forming.
- **Lean counterexamples**:
  - `Papers.arxiv_2105_13885.conformal_and_star_yamabe_converse_counterexample` in [`SolitonTheorems.lean`](Papers/arxiv_2105_13885/SolitonTheorems.lean), using the nowhere-vanishing rotational Killing vector field $\tau(x, y, z) = (-y, x, 0)$ on $\mathbb{R}^3 \setminus \{x = y = 0\}$ with the flat Euclidean metric ($p = -2/3$, $\lambda = 0$) and a nonzero $(1, 1)$-tensor field $\varphi(u, v, w) = (-v, u, 0)$ ($r^* = 0$, $\lambda = 0$).
  - `Papers.arxiv_2105_13885.conformal_yamabe_converse_connections_counterexample` in [`SolitonTheorems.lean`](Papers/arxiv_2105_13885/SolitonTheorems.lean), extending the same counterexample with $\rho = 0$ to both the semi-symmetric metric connection $\bar{\nabla}$ (Theorem 3.3, Corollary 3.4) and the projective semi-symmetric connection $\tilde{\nabla}$ (Theorem 3.5, Corollary 3.6).
  - `Papers.arxiv_2105_13885.conformal_and_star_yamabe_concurrent_converse_counterexample` in [`SolitonTheorems.lean`](Papers/arxiv_2105_13885/SolitonTheorems.lean), using $\tau(x, y, z) = (x - y, x + y, z)$ on $\mathbb{R}^3 \setminus \{x = y = 0\}$ ($\pounds_\tau g = 2g$) to refute the concurrent `(ii)` converse claims across $\nabla$ ($p = 4/3$, $\lambda = 0$), $\bar{\nabla}$ and $\tilde{\nabla}$ with $\rho = 0$, and $*$-Yamabe solitons ($\lambda = -1 = r^* - 1$).
- **Repaired statements**: `theorem_3_1`, `theorem_3_3`, `theorem_3_5`, `theorem_4_1`, and `corollary_3_2_*`, `corollary_3_4_*`, `corollary_3_6_*`, `corollary_4_2_*` in [`SolitonTheorems.lean`](Papers/arxiv_2105_13885/SolitonTheorems.lean), proving the forward implication established by the paper's derivations.

---

### 4. Constant-frame-coefficient field and scalar field $p$ in the 3D example ((5.1), (5.7))

- **Source location**: Section 5 (`main.tex`, lines 343–395), especially equations (5.1) and (5.7).
- **Discrepancy**:
  1. On $M = \{(x, y, z) \in \mathbb{R}^3 \mid z \neq 0\}$ with orthonormal frame $e_1 = z^2 \partial_x$, $e_2 = z^2 \partial_y$, $e_3 = \partial_z$ and Levi-Civita connection $\nabla_{e_1}e_1 = \frac{2}{z}e_3$, $\nabla_{e_1}e_3 = -\frac{2}{z}e_1$, $\nabla_{e_2}e_2 = \frac{2}{z}e_3$, $\nabla_{e_2}e_3 = -\frac{2}{z}e_2$ (all other pairs zero), the paper defines $Y = a_2 e_1 + b_2 e_2 + c_2 e_3$ with constant positive coefficients $a_2, b_2, c_2 \in \mathbb{R}^+$, chooses $\alpha(U) = g(U, \frac{2}{z}e_3)$, and claims (5.1) ($\nabla_X Y = \phi X + \alpha(X) Y$) holds for $X = a_1 e_1 + b_1 e_2 + c_1 e_3$ with a formula for $\phi$ depending on $(a_1, b_1, c_1)$. Because $a_2, b_2, c_2$ are constant, $\nabla_{e_3} Y = 0$, whereas $\phi e_3 + \alpha(e_3) Y$ has $e_1$-component $\frac{2 a_2}{z} \neq 0$ (and a scalar function $\phi$ on $M$ cannot depend on the tangent vector $X$).
  2. In (5.7) and the subsequent formula for $\lambda$ (lines 381–394), writing $\lambda = -\frac{32}{z^2} - \phi - \frac{1}{3}\alpha(Y) + \frac{1}{2}(p + \frac{2}{3}) = \mathrm{constant}$ when $\phi + \frac{1}{3}\alpha(Y) = O(1/z)$ requires the scalar field $p$ itself to vary spatially with $z$ rather than being spatially constant on $M$.
- **Lean counterexamples**:
  - `Papers.arxiv_2105_13885.example3D_torseForming_constant_coeff_false` in [`Example3D.lean`](Papers/arxiv_2105_13885/Example3D.lean), proving that no positive-coefficient constant frame field $Y = a_2 e_1 + b_2 e_2 + c_2 e_3$ ($a_2 > 0$) satisfies `IsTorseForming example3DCov Y φ α` with $\alpha(U) = g(U, \frac{2}{z}e_3)$ for any scalar function $\phi : M \to \mathbb{R}$.
  - `Papers.arxiv_2105_13885.example3D_section5_constant_p_false` in [`Example3D.lean`](Papers/arxiv_2105_13885/Example3D.lean), proving that no spatially constant $p_0 \in \mathbb{R}$ makes $-\frac{32}{z^2} - \frac{c_1}{z} + \frac{1}{2}(p_0 + \frac{2}{3})$ constant on $M$.
- **Repaired witness**: `Papers.arxiv_2105_13885.example3D_concircular_soliton_witness` in [`Example3D.lean`](Papers/arxiv_2105_13885/Example3D.lean) constructs the smooth concircular vector field $\tau = z^{-2}\partial_z = z^{-2}e_3$ ($\nabla_X \tau = -\frac{2}{z^3} X$, so $\phi = -\frac{2}{z^3}$ and $\alpha = 0$) on $(M, g)$ together with $p = \frac{64}{z^2} - \frac{4}{z^3} - \frac{2}{3}$ and $\lambda = 0$, verifying both `IsConformalYamabeSoliton` and `corollary_3_2_concircular`.
