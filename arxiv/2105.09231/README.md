# Formalization of *On Cosymplectic Conformal Connections* (`arXiv:2105.09231v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Punam Gupta's *On Cosymplectic Conformal Connections* (`arXiv:2105.09231v1`, `main.tex`). All definitions, intermediate identities, propositions, theorems, amended statements, non-vacuity witnesses, and source-formalization note counterexamples are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open-conjecture assumptions.

Several statements and intermediate equations in `arXiv:2105.09231v1` require amended hypotheses or corrected signs/coefficients (`Theorem 1.2`, `Theorem 1.3`, `Theorem 1.5`, `Proposition 3.1`, and `11` intermediate Section 4 equations); in each case the Lean formalization establishes the repaired mathematical result together with a concrete compiling counterexample refuting the unguarded or misprinted source formula (see `## Formalization Notes`).

## Formalization Notes

All citations below refer to the compiled source `main.tex` of `arXiv:2105.09231v1` (*On Cosymplectic Conformal Connections*, Punam Gupta, 2021). Every discrepancy below is accompanied by a compiling Lean 4 counterexample on genuine canonical geometric carriers satisfying all standing assumptions of the paper, together with the repaired Lean theorem.

---

### 1. Schouten Coefficient Formula in `Theorem 1.2` (`main.tex:149`; also `main.tex:132`)

- **Printed statement (`main.tex:139–151`)**: States Weyl's theorem that for $n > 3$, a Riemannian manifold is conformally flat iff $C_{kji}^h = 0$ where
  $$C_{kji}^h = K_{kji}^h + \delta_k^h C_{ji} - \delta_j^h C_{ki} + C_k^h g_{ji} - C_j^h g_{ki}, \qquad C_{ji} = p_{ji},$$
  referring back to $p_{ji} = \nabla_j p_i - p_j p_i + \frac{1}{2}\lambda p_t p^t g_{ji}$ at `main.tex:132` (`Eq. (1.3)`, which also prints an extraneous $\lambda$ factor alongside $p_t p^t$).
- **Note**: Substituting $C_{ji} = p_{ji}$ makes $C_{kji}^h$ depend on the flattening conformal factor $p$ (for which $\tilde{g} = e^{2p} g$ is locally Euclidean) rather than the negative Schouten tensor $C_{ji} = -P_{ji} = -\frac{1}{n-2}\bigl(K_{ji} - \frac{K}{2(n-1)} g_{ji}\bigr)$. When $\tilde{g} = e^{2p} g$ is flat, $0 = R_{\tilde{g}} = R_g - \mathrm{KN}(p_2, g)$ gives $\mathrm{KN}(p_2, g) = R_g$, so the literal $+p_{ji}$ formula yields $2 K_{kji}^h \neq 0$ for any conformally flat non-flat metric.
- **Lean counterexample**: `Papers.arxiv_2105_09231.not_weylTheorem_with_pji_subst` ([`KahlerConformal.lean`](Papers/arxiv_2105_09231/KahlerConformal.lean)) takes `E4 = EuclideanSpace ℝ (Fin 4)` with the locally conformally flat metric $g = e^{2 x_0} g_0$ and the flattening conformal factor $p(x) = -x_0$, proving `g.IsLocallyConformallyFlat`, $e^{2p} g = g_0$ (flat Euclidean metric), and $K_{kji}^h + \delta_k^h p_{ji} - \dots = 2 K_{kji}^h \neq 0$ at $x_0 = 0$.
- **Amended formalization**: `Papers.arxiv_2105_09231.isLocallyConformallyFlat_iff_riemannianWeylTensor_eq_zero` ([`KahlerConformal.lean`](Papers/arxiv_2105_09231/KahlerConformal.lean)) proves the Weyl characterization for boundaryless smooth Riemannian manifolds with `4 ≤ Module.finrank ℝ E` using `riemannianSchoutenNeg` ($C_{ji} = -P_{ji}$) via `Bundle.ContMDiffRiemannianMetric.isLocallyConformallyFlat_iff_weylTensor_eq_zero_of_boundaryless` in [`PaperLib/Geometry/Riemannian/WeylSchouten.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/WeylSchouten.lean). For $p_{ji}$ in `main.tex:132`, `conformalRiemannianP2` uses $\frac{1}{2}\lVert\nabla p\rVert^2 g_{ji}$ without the duplicate $\lambda$ factor.

---

### 2. Missing Dimension Bound (`4 ≤ dim M`) in `Theorem 1.3` (`main.tex:156–183`)

- **Printed statement (`main.tex:156–183`)**: States Yano's complex conformal connection theorem on an arbitrary Kählerian manifold without a dimension restriction, concluding that $D$ has components $\Gamma_{ji}^h$ with $q_i = -p_t \varphi_i^t$.
- **Note**: In real dimension $n = 2$ (complex dimension $1$), the contracted compatibility trace carries a factor $(n - 2)$, which vanishes identically when $n = 2$. Consequently, any smooth vector field $U$ yields a distinct connection satisfying all three defining conditions for $p = 0$.
- **Lean counterexample**: `Papers.arxiv_2105_09231.counterexample_2d_kahler_conformal` ([`KahlerConformal.lean`](Papers/arxiv_2105_09231/KahlerConformal.lean)) exhibits `flatKahler2` on `EuclideanSpace ℝ (Fin 2)` with `p = 0` and $U = e_0$, proving `SatisfiesComplexConformalConditions`, $U(0) \neq \mathrm{kahlerGradQ}\, \mathrm{flatKahler2}\, 0\, 0 = 0$, and `kahlerAffineConnection flatKahler2 0 U ≠ complexConformalConnection flatKahler2 0`.
- **Amended formalization**: `Papers.arxiv_2105_09231.theorem_1_3` and `theorem_1_3_of_addOneForm` ([`KahlerConformal.lean`](Papers/arxiv_2105_09231/KahlerConformal.lean)) add the hypothesis `4 ≤ Module.finrank ℝ E`.

---

### 3. Missing Dimension Bound (`4 ≤ dim M`) in `Theorem 1.5` (`main.tex:212–245`)

- **Printed statement (`main.tex:212–245`)**: States Yano's contact conformal connection characterization on an arbitrary Sasakian manifold without requiring $n \ge 4$ (i.e., $n = 2m + 1 \ge 5$, or $m \ge 2$).
- **Note**: The horizontal contraction of $D_j \varphi_i^h = 0$ carries the factor $(n - 3)$, which vanishes in dimension $n = 3$. Hence in dimension $3$ the horizontal part of the torsion vector field is unconstrained.
- **Lean counterexample**: `Papers.arxiv_2105_09231.counterexample_3d_sasakian_conformal` ([`SasakianConformal.lean`](Papers/arxiv_2105_09231/SasakianConformal.lean)) constructs a smooth nonzero horizontal field $q' = \varphi(\nabla h)$ on the `3`-sphere `negPhiAC (stdSphereSasakianStructure 1)` (`dim = 3`, `IsAlphaSasakian (-1)`) with $p = 0$, proving `U = q' - ξ` satisfies all four axioms of `SatisfiesContactConformalConditions` while $U(x_0) \neq \mathrm{cosymplecticGradQ}\, S\, 0\, x_0 - \xi(x_0)$ and the resulting affine connection differs from `contactConformalConnection S 0`.
- **Amended formalization**: `Papers.arxiv_2105_09231.theorem_1_5`, `theorem_1_5_of_addOneForm`, and `theorem_1_5_blair` ([`SasakianConformal.lean`](Papers/arxiv_2105_09231/SasakianConformal.lean)) add `4 ≤ Module.finrank ℝ E`.

---

### 4. Section 3 Contraction (`main.tex:441`) and Missing Dimension Bound in `Proposition 3.1` (`main.tex:474–500`)

- **Printed statements**:
  - `main.tex:441` (`Eq. (3.6)`) writes the trace of $D_j \varphi_i^h = 0$ as
    $$n(p_t \varphi_i^t + q_i) + \eta_i \eta_t q^t = 0.$$
  - `Proposition 3.1` (`main.tex:474–500`, `Eq. (3.11)`) omits the dimension assumption $n \ge 4$ ($m \ge 2$). (Additionally, `main.tex:498` prints `u^h = u_t g^{th}` where `q^h = q_t g^{th}` is meant.)
- **Note**: Because $\varphi_j^j = 0$, $\eta_t \varphi_i^t = 0$, $\varphi_j^t \varphi_t^j = -(n - 1)$, and $\delta_j^j - \eta_j \eta^j = n - 1$, contracting `Eq. (3.4)` yields
  $$(n - 3)(p_t \varphi_i^t + q_i) + 2 \eta_i (\eta_t q^t) = 0,$$
  not $n(p_t \varphi_i^t + q_i) + \eta_i \eta_t q^t = 0$. Consequently, in dimension $n = 3$ the horizontal coefficient $(n - 3)$ vanishes, allowing arbitrary smooth horizontal torsion $q$ with $\eta(q) = 0$ when $p = 0$.
- **Lean proofs & counterexample**:
  - `Papers.arxiv_2105_09231.contraction_covDerivPhiOf_eq_zero` ([`CosymplecticConformal.lean`](Papers/arxiv_2105_09231/CosymplecticConformal.lean)) proves the exact trace identity with factor `(Module.finrank ℝ E : ℝ) - 3` and `+ 2 * S.η x v * S.η x Q`.
  - `Papers.arxiv_2105_09231.counterexample_3d_cosymplectic_conformal` ([`CosymplecticConformal.lean`](Papers/arxiv_2105_09231/CosymplecticConformal.lean)) constructs a smooth nonzero horizontal vector field $q$ on `standardCosymplecticR3` (`dim = 3`) with $p = 0$ satisfying all four axioms of `SatisfiesContactConformalConditions` while $q(0) \neq \mathrm{cosymplecticGradQ}\, \mathrm{standardCosymplecticR3}\, 0\, 0$ and `cosymplecticAffineConnection ≠ cosymplecticConformalConnection`.
- **Amended formalization**: `Papers.arxiv_2105_09231.proposition_3_1` and `proposition_3_1_of_addOneForm` ([`CosymplecticConformal.lean`](Papers/arxiv_2105_09231/CosymplecticConformal.lean)) add `4 ≤ Module.finrank ℝ E`.

---

### 5. Section 4 Zero-Curvature Reductions: Sign Flips and $(m - 2)$ Denominators (`main.tex:592–705`)

- **Printed equations**: Under the assumption $R_{kji}^h = 0$ (`Eq. (4.11)`), `main.tex` reverses the sign of the $\beta$ term starting at line 592 and `Eq. (4.12)` (line 602), which propagates sign and $(m - 2)$ denominator discrepancies across `11` intermediate equations (using $\lambda = p_t p^t$ and $\varphi(u, v) = \langle \varphi u, v \rangle$):

| Location (`main.tex`) | Printed formula | True formula (proved in Lean) |
|:--- |:--- |:--- |
| `line 592` | $\dots + \alpha_{kj}\varphi_i^h - \varphi_{kj}\beta_i^h$ | $\dots + \alpha_{kj}\varphi_i^h + \varphi_{kj}\beta_i^h$ |
| `line 602` (`Eq. (4.12)`) | $\dots + \alpha_{kj}\varphi_{ih} - \varphi_{kj}\beta_{ih}$ | $\dots + \alpha_{kj}\varphi_{ih} + \varphi_{kj}\beta_{ih}$ |
| `line 618` | $(\alpha_{kj} + \beta_{kj})\varphi_{ih} = (\alpha_{ih} + \beta_{ih})\varphi_{kj}$ | $(\alpha_{kj} - \beta_{kj})\varphi_{ih} = (\alpha_{ih} - \beta_{ih})\varphi_{kj}$ |
| `lines 638–639` (`Eq. (4.15)`) | $\beta_{kj} = \frac{1}{m}(-p_t^t + 2 p_t p^t)\varphi_{kj} + 2 q_{kj}$ | $\beta_{kj} = \frac{1}{m}(p_t^t + 2 p_t p^t)\varphi_{kj} - 2 q_{kj}$ |
| `line 650` (`Eq. (4.16)`) | $(m - 2)p_t p^t + p_t^t = 0$ | $(m + 2)p_t p^t + p_t^t = 0$ |
| `line 654` (`Eq. (4.17)`) | $\beta_{kj} = p_t p^t \varphi_{kj} + 2 q_{kj}$ | $\beta_{kj} = -p_t p^t \varphi_{kj} - 2 q_{kj}$ |
| `line 662` (`Eq. (4.18)`) | $\beta_{jk}\varphi_s^j = -2 p_{ks} - p_t p^t(g_{ks} - \eta_k\eta_s)$ | $\beta(\varphi u, v) = 2 p_2(u, v) + \lambda(g(u, v) - \eta(u)\eta(v))$ |
| `line 667` (`Eq. (4.19)`) | $\alpha_{kj}\varphi_s^j = 2 p_{ks} - p_t p^t(g_{ks} - \eta_k\eta_s)$ | $\alpha(u, \varphi v) = -2 p_2(u, v) + \lambda(g(u, v) - \eta(u)\eta(v))$ |
| `line 698` | $p_t p^t = \frac{L}{m - 2}$ | $p_t p^t = \frac{L}{m + 2}$ |
| `line 702` (`Eq. (4.25)`) | $\alpha_{ji} = 2 M_{ji} + \frac{L}{m - 2}\varphi_{ji}$ | $\alpha_{ji} = 2 M_{ji} + \frac{L}{m + 2}\varphi_{ji}$ |
| `line 705` (`Eq. (4.26)`) | $\beta_{ji} = -2 M_{ji} + \frac{L}{m - 2}\varphi_{ji}$ | $\beta_{ji} = 2 M_{ji} - \frac{L}{m + 2}\varphi_{ji}$ |

- **Note on `Theorem 4.1`**: Despite these `11` intermediate discrepancies, the main theorem `Theorem 4.1` itself ($B_{kjih} = 0$) remains true—indeed cleanly for all $m \ge 2$ (`theorem_4_1_of_two_le`, without division by $m - 2$), and in particular for $m > 2$ (`theorem_4_1`), because the sign reversals in `Eq. (4.12)`, `Eq. (4.25)`, and `Eq. (4.26)` cancel upon substitution into the Bochner tensor (`Eq. (2.4)`).
- **Lean counterexample**: `Papers.arxiv_2105_09231.counterexample_section4_errata` ([`Section4Counterexample.lean`](Papers/arxiv_2105_09231/Section4Counterexample.lean)) constructs an explicit `7`-dimensional ($m = 3 > 2$) curved cosymplectic manifold `(Section4Manifold, g7Metric, s7Structure)` with global warped/coframe metric and linear conformal potential $p(x) = x_0$. It proves all hypotheses of `Theorem 4.1` hold (`s7Structure.IsCosymplectic`, `IsCosymplecticConformalConnection`, $R^D \equiv 0$, $B \equiv 0$), computes $\lambda(0) = 1$, $L(0) = 5$, $\alpha_{01} = 4$, $\alpha_{23} = 2$, $\beta_{01} = 2$, $\beta_{23} = 0$, and provides an explicit counterexample to all `11` printed equations above at the origin.
- **Amended formalization**: `riemannCurvatureTensor_eq_of_curvatureTensor_eq_zero`, `conformalAlpha_sub_conformalBeta_eq`, `conformalBeta_eq_sub_two_conformalQ2_of_two_le`, `trace_conformalP2_add_conformalLambda_eq_zero`, `conformalBeta_eq_neg_two_conformalQ2_sub_conformalLambda`, `conformalLambda_eq_cosymplecticBochnerScalarL_div`, `conformalAlpha_eq_of_curvatureTensor_eq_zero`, `conformalBeta_eq_of_curvatureTensor_eq_zero`, and `theorem_4_1_of_two_le` in [`CurvatureVanishing.lean`](Papers/arxiv_2105_09231/CurvatureVanishing.lean).

## Source & Attribution

- **Title**: *On Cosymplectic Conformal Connections*
- **Author(s)**: Punam Gupta
- **Copyright**: Copyright © 2021 Punam Gupta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.09231 (`arXiv:2105.09231v1`); arXiv math.DG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- **Canonical carriers**: Built directly on smooth Riemannian manifolds (`Bundle.ContMDiffRiemannianMetric`, `RiemannianBundle`, `IsContMDiffRiemannianBundle`, `CovariantDerivative`, `leviCivitaConnection`, `mgradient`, `hessian`, `divergence`, Weyl/Schouten/Cotton tensors from `TauCeti`), smooth Kähler structures (`TauCeti.SmoothAlmostComplexStructure`, `IsRiemannianHermitian`, `IsKahlerStructure`), almost contact metric / Sasakian / cosymplectic structures (`AlmostContactMetricStructure`, `IsCosymplectic`, `IsAlphaSasakian`, `standardCosymplecticR3`, `stdSphereSasakianStructure`), and the manifold-level Weyl–Schouten theorem in [`PaperLib/Geometry/Riemannian/WeylSchouten.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/WeylSchouten.lean).
- **Index and sign conventions**:
  - `cov Y x v` represents $D_v Y$ at $x$; `cov.addOneForm A Y x v = cov Y x v + A x (Y x) v` encodes $\Gamma_{ji}^h$ with $j \leftrightarrow v$ and $i \leftrightarrow Y(x)$.
  - `phiForm S x u v = ⟪S.φ x u, v⟫_ℝ` represents $\varphi_{ji} = \varphi_j^t g_{ti}$, and `cosymplecticGradQ S p x = S.φ x (mgradient I p x)` represents $q^h = \varphi_t^h p^t$ ($q_i = -p_t \varphi_i^t$).
  - For Sasakian manifolds (`Theorems 1.5–1.6`), Yano's 1977 sign convention ($(\nabla_u \varphi)v = \eta(v)u - g(u,v)\xi$, i.e. `IsAlphaSasakian (fun _ ↦ -1)`) is bridged to Blair/`TauCeti`'s `+1` convention (`IsSasakian`) via the sign flip `negPhiAC`, with explicit theorems provided in both conventions (`theorem_1_5`, `theorem_1_5_blair`, `theorem_1_6`, `theorem_1_6_blair`).
- **Curvature convention**: `cov.curvatureTensor x u v w` matches $R_{kji}^h$ with $(k, j, i) \leftrightarrow (u, v, w)$ and `cov.riemannCurvatureTensor x u v w z = ⟪R(u, v) w, z⟫_ℝ = R_{kjih}`.

## Module Map

| File | Contents |
|:--- |:--- |
| [`PaperLib/Geometry/Riemannian/WeylSchouten.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/WeylSchouten.lean) | Manifold-level Weyl–Schouten conformal flatness theorem (`dim ≥ 3`, `dim ≥ 4`, `dim = 3`) lifted from model space via chart cutoff and local Riemannian isometries |
| [`Defs.lean`](Papers/arxiv_2105_09231/Defs.lean) | Conformal/homothetic diffeomorphisms (`Definition 1.1`), Riemannian and cosymplectic conformal connections, and Eum's cosymplectic Bochner tensor |
| [`KahlerConformal.lean`](Papers/arxiv_2105_09231/KahlerConformal.lean) | Riemannian conformal connection (`Eq. (1.2)`), repaired Weyl theorem (`Theorem 1.2`) + `C_{ji} = p_{ji}` counterexample, and Yano's complex conformal connection (`Theorem 1.3`, `4 ≤ dim M`) + `2D` counterexample |
| [`KahlerBochner.lean`](Papers/arxiv_2105_09231/KahlerBochner.lean) | Kähler Bochner curvature tensor, vanishing theorem under flat complex conformal connection (`Theorem 1.4`), and flat `4D` check |
| [`KahlerCurvedModel.lean`](Papers/arxiv_2105_09231/KahlerCurvedModel.lean) | Curved `4D` Kähler manifold `(CurvedKahler4, g4Metric, j4Structure)` with `p(x) = x₀` (`λ = 1`, `R^g ≠ 0`, `R^D = 0`, `B = 0`) jointly witnessing `Theorem 1.4` |
| [`SasakianConformal.lean`](Papers/arxiv_2105_09231/SasakianConformal.lean) | `negPhiAC` Yano/Blair bridge, Yano's contact conformal connection (`Theorem 1.5`, `4 ≤ dim M`), and `3D` `S³` counterexample |
| [`SasakianBochner.lean`](Papers/arxiv_2105_09231/SasakianBochner.lean) | Sasakian Reeb curvature identities, contact Bochner tensor API, and horizontal curvature formula for `contactConformalConnection` |
| [`SasakianBochnerVanishing.lean`](Papers/arxiv_2105_09231/SasakianBochnerVanishing.lean) | Vanishing of the contact Bochner tensor (`Theorem 1.6`, both conventions) and independent `S^{2m+1}` tensor-vanishing check |
| [`SasakianCurvedModel.lean`](Papers/arxiv_2105_09231/SasakianCurvedModel.lean) | Curved `5D` Heisenberg Sasakian space form `(HeisenbergSasakian5, g5Metric, h5Structure)` (`scal = -4`, `p = 0`, `R^D = 0`, `B = 0`) jointly witnessing `Theorem 1.6` in Yano and Blair conventions |
| [`CosymplecticBochner.lean`](Papers/arxiv_2105_09231/CosymplecticBochner.lean) | Section 2 cosymplectic characterizations (`∇φ = 0 ∧ ∇ξ = 0 ↔ IsCosymplectic`, `dη = 0`, `dΦ = 0`), curvature/Ricci symmetries, Bochner identities, `standardCosymplecticOdd`, and curved `S² × ℝ⁵` witness |
| [`CosymplecticConformal.lean`](Papers/arxiv_2105_09231/CosymplecticConformal.lean) | Section 3 Koszul uniqueness and existence (`Proposition 3.1`, repaired `4 ≤ dim M`), horizontal metric compatibility (`Proposition 3.2`), `3D` counterexample on `standardCosymplecticR3`, and `5D` witness |
| [`CurvatureFormula.lean`](Papers/arxiv_2105_09231/CurvatureFormula.lean) | Section 4 curvature tensor formula (`Eq. (4.1)`) for `cosymplecticConformalConnection` and auxiliary tensor identities |
| [`CurvatureVanishing.lean`](Papers/arxiv_2105_09231/CurvatureVanishing.lean) | Repaired Section 4 zero-curvature reductions, sharp cosymplectic Bochner vanishing (`Theorem 4.1`, `2 ≤ m` and `2 < m`), and flat `7D` witness |
| [`Section4Counterexample.lean`](Papers/arxiv_2105_09231/Section4Counterexample.lean) | Explicit `7D` curved cosymplectic manifold `(Section4Manifold, g7Metric, s7Structure)` jointly satisfying `Theorem 4.1` and refuting all `11` Section 4 sign and `(m - 2)` denominator errors |

## Source Correspondence

| Source Location (`main.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1, `Definition 1.1` (lines 83–91, `Eq. (1.1)`) | `IsConformalMappingWith`, `IsConformalMapping`, `IsHomotheticMapping`, `isConformalMappingWith_refl`, `isHomotheticMapping_refl`, `IsConformalMappingWith.{trans,symm}` | `Defs.lean`, `KahlerConformal.lean` |
| Section 1 prose (lines 93–103) | `torsion_eq_zero_and_isMetricCompatible_iff_isLeviCivitaConnection` | `KahlerConformal.lean` |
| Section 1, `Eq. (1.2)`–`Eq. (1.3)` (lines 105–133) | `conformalAffineConnection`, `derivBilinearTensor_rescaledMetricCLM_conformalAffineConnection`, `conformalAffineConnection_eq_leviCivitaConnection_rescale`, `curvatureTensor_conformal_rescale`, `curvatureTensor_conformalAffineConnection` | `Defs.lean`, `KahlerConformal.lean` |
| Section 1, `Theorem 1.2` (lines 139–151) | `isLocallyConformallyFlat_iff_riemannianWeylTensor_eq_zero`, `not_weylTheorem_with_pji_subst` | Repaired `C_{ji} = -P_{ji}`; see `## Formalization Notes` item 1 |
| Section 1, `Theorem 1.3` (lines 156–183) | `theorem_1_3`, `theorem_1_3_of_addOneForm`, `complexConformalConnection_satisfiesComplexConformalConditions`, `counterexample_2d_kahler_conformal` | Repaired `4 ≤ dim M`; see `## Formalization Notes` item 2 |
| Section 1, `Theorem 1.4` (lines 188–207) | `kahlerBochnerTensor`, `curvatureTensor_complexConformalConnection`, `theorem_1_4`, `theorem_1_4_exists`, `curvedKahler4_theorem_1_4_witness`, `flatKahler4_nonvacuity` | `KahlerBochner.lean`, `KahlerCurvedModel.lean` |
| Section 1, `Theorem 1.5` (lines 212–245) | `negPhiAC`, `contactConformalConnection`, `blairContactConformalConnection`, `theorem_1_5`, `theorem_1_5_blair`, `theorem_1_5_converse`, `counterexample_3d_sasakian_conformal` | Repaired `4 ≤ dim M`; see `## Formalization Notes` item 3 |
| Section 1, `Theorem 1.6` (lines 250–273) | `contactBochnerTensor`, `curvatureTensor_contactConformalConnection_horiz`, `theorem_1_6`, `theorem_1_6_blair`, `heisenbergSasakian5_theorem_1_6_witness`, `heisenbergSasakian5_theorem_1_6_blair_witness` | `SasakianBochner.lean`, `SasakianBochnerVanishing.lean`, `SasakianCurvedModel.lean` (plus `contactBochnerTensor_stdSphereSasakianStructure_eq_zero` on `S^{2m+1}`) |
| Section 2.1 (lines 286–342, `Eq. (2.1)`–`Eq. (2.3)`) | `phiForm_swap`, `horizProj`, `horizInner`, `isCosymplectic_iff_covDerivPhi_and_covDeriv_xi`, `isCosymplectic_extDerivEta_eq_zero`, `isCosymplectic_extDerivPhi_eq_zero` | `Defs.lean`, `CosymplecticBochner.lean` |
| Section 2.2 (lines 344–395, `Eq. (2.4)`) | `cosymplecticBochnerScalarL`, `cosymplecticBochnerL`, `cosymplecticBochnerM`, `cosymplecticBochnerTensor`, `trace_cosymplecticBochnerL`, `cosymplecticBochnerCov_*`, `eta_cosymplecticBochnerTensor`, `sum_cosymplecticBochnerCov_phi`, `sphereR5Cosymplectic_bochner_nonzero` | `Defs.lean`, `CosymplecticBochner.lean` |
| Section 3, `Eq. (3.1)`–`Eq. (3.10)` (lines 398–472) | `cosymplecticAffineConnection_derivBilinearTensor_rescaledMetric`, `cosymplecticAffineConnection_torsion`, `eq_cosymplecticAffineConnection_of_metric_torsion`, `covDerivPhiOf_cosymplecticAffineConnection`, `contraction_covDerivPhiOf_eq_zero`, `cosymplecticAffineConnection_ξ`, `mgradient_eq_neg_phi_cosymplecticGradQ` | Repaired trace `n - 3` in `contraction_covDerivPhiOf_eq_zero` |
| Section 3, `Proposition 3.1` (lines 474–500, `Eq. (3.11)`) | `proposition_3_1`, `proposition_3_1_of_addOneForm`, `cosymplecticConformalConnection_satisfiesContactConformalConditions`, `counterexample_3d_cosymplectic_conformal`, `nontrivial_cosymplecticConformalConnection_witness` | Repaired `4 ≤ dim M`; see `## Formalization Notes` item 4 |
| Section 3, `Proposition 3.2` (lines 505–510) | `proposition_3_2` | `CosymplecticConformal.lean` |
| Section 4, `Eq. (4.1)`–`Eq. (4.10)` (lines 518–578) | `curvatureTensor_cosymplecticConformalConnection`, `riemannCurvatureTensor_cosymplecticConformalConnection`, `conformalP2_symm`, `conformalAlpha_eq_sub_conformalQ2`, `trace_conformalP2`, `conformalP2_eq_conformalQ2_phi`, `sum_phi_conformalAlpha`, `sum_phi_conformalBeta` | `CurvatureFormula.lean` |
| Section 4, `Eq. (4.11)`–`Eq. (4.26)` (lines 581–711) | `riemannCurvatureTensor_eq_of_curvatureTensor_eq_zero`, `conformalQ2_skew_of_two_le`, `conformalAlpha_sub_conformalBeta_eq`, `conformalBeta_eq_sub_two_conformalQ2_of_two_le`, `trace_conformalP2_add_conformalLambda_eq_zero`, `conformalBeta_eq_neg_two_conformalQ2_sub_conformalLambda`, `ricciTensor_eq_of_curvatureTensor_eq_zero`, `scalarCurvature_eq_of_curvatureTensor_eq_zero`, `conformalP2_eq_neg_cosymplecticBochnerL`, `conformalQ2_eq_neg_cosymplecticBochnerM`, `conformalLambda_eq_cosymplecticBochnerScalarL_div`, `conformalAlpha_eq_of_curvatureTensor_eq_zero`, `conformalBeta_eq_of_curvatureTensor_eq_zero` | Amended signs and `(m + 2)` denominators; see `## Formalization Notes` item 5 |
| Section 4, `Theorem 4.1` (lines 714–718) | `theorem_4_1_of_two_le` (`2 ≤ m`), `theorem_4_1` (`2 < m`), `theorem_4_1_witness_7d`, `counterexample_section4_errata` | `CurvatureVanishing.lean`, `Section4Counterexample.lean` |
