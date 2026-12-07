# Formalization of `arXiv:2104.11053`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mancho Manev** and **Veselina Tavkova**, *Almost paracontact almost paracomplex Riemannian manifolds as extensions of 2-dimensional space-forms* (`arXiv:2104.11053`; *Acta Mathematica Universitatis Comenianae*, 91(1), 2022, 69–79).

## Formalization Notes

Three minor formula and index discrepancies appear in the compiled text of Mancho Manev and Veselina Tavkova, *Almost paracontact almost paracomplex Riemannian manifolds as extensions of 2-dimensional space-forms* (`arXiv:2104.11053`; `main.tex`). None affect the proofs of Proposition 2.1, Theorems 2.2–2.4, Proposition 3.1, Theorem 3.2, Proposition 3.3, Theorem 3.4, or Corollary 3.5 under their stated hypotheses. Each discrepancy is documented below together with its repaired formal statement and a compiling counterexample on genuine manifold models in [`HyperbolicModels.lean`](Papers/arxiv_2104_11053/HyperbolicModels.lean).

### 1. Projection coefficients $\lambda$ and $\mu$ in `\eqref{Fi3}` (`main.tex`, lines 355 and 361)

- **Printed statement**: Following `F^8` and `F^9` in `\eqref{Fi3}` (`main.tex`, lines 355 and 361), the paper writes
  $$\lambda = F_{110} = -F_{220}, \qquad \mu = F_{120} = -F_{210}.$$
- **Note**: Those identities hold within pure $\mathcal{F}_8$ (where $\theta_0 = F_{110} + F_{220} = 0$) and pure $\mathcal{F}_9$ (where $\theta^*_0 = F_{120} + F_{210} = 0$), respectively, but do not hold for arbitrary 3-dimensional apapR manifolds satisfying `\eqref{t3}`. Indeed, when $F = \sum_{s=1}^{11} F^s$, decomposing the $(1, 1, 0)$, $(2, 2, 0)$ and $(1, 2, 0)$, $(2, 1, 0)$ blocks into symmetric trace parts ($\theta_0 = F_{110} + F_{220}$ in $F^4$, $\theta^*_0 = F_{120} + F_{210}$ in $F^5$) and skew parts yields the general projection coefficients
  $$\lambda = \frac{1}{2}(F_{110} - F_{220}), \qquad \mu = \frac{1}{2}(F_{120} - F_{210}).$$
- **Counterexamples (`erratum_Fi3_lambda_mu_counterexample` in `HyperbolicModels.lean`)**:
  1. On the hyperbolic extension `HypManifold flatParacomplex2D` (an $\mathcal{F}_4$-manifold with $\theta_0 = -2$), any adapted $\phi$-basis satisfies $F_{110} = F_{220} = -1$, so $F_{110} \neq -F_{220}$, while $\frac{1}{2}(F_{110} - F_{220}) = 0$.
  2. On the cone `ConeManifold flatParacomplex2D` at $t = 1$ (an $\mathcal{F}_5$-manifold with $\theta^*_0 = -2$), any adapted $\phi$-basis satisfies $F_{120} = F_{210} = -1$, so $F_{120} \neq -F_{210}$, while $\frac{1}{2}(F_{120} - F_{210}) = 0$.
- **Amended formalization**: `gmgComponent3D` and `sum_gmgComponent3D_eq_tensorF` in [`Preliminaries.lean`](Papers/arxiv_2104_11053/Preliminaries.lean) use $\lambda = \frac{1}{2}(F_{110} - F_{220})$ and $\mu = \frac{1}{2}(F_{120} - F_{210})$.

### 2. Typographical index in `\eqref{Fijk14}` (`main.tex`, line 918)

- **Printed statement**: In `\eqref{Fijk14}` (`main.tex`, line 918), the non-zero components of $F^4$ on $\mathcal{S}(\mathcal{N})$ are listed as
  $$F^4_{101} = F^4_{110} = F^4_{202} = F^4_{212} = \frac{1}{2}\theta_0.$$
- **Note**: The fourth entry $F^4_{212}$ is a typographical slip for $F^4_{220}$. By `\eqref{Fi3}`,
  $$F^4(x, y, z) = \frac{1}{2}\theta_0\bigl\{x^1(y^0 z^1 + y^1 z^0) + x^2(y^0 z^2 + y^2 z^0)\bigr\},$$
  which gives $F^4_{220} = \frac{1}{2}\theta_0 = -1$ and $F^4_{212} = 0$.
- **Counterexample (`erratum_Fijk14_counterexample` in `HyperbolicModels.lean`)**: On `HypManifold flatParacomplex2D` at $t = 1$, $F^4(e_2, e_1, e_2) = 0 \neq -1 = \frac{1}{2}\theta_0 = F^4(e_2, e_2, e_0)$.
- **Amended formalization**: `hyp_gmgComponents_F1_F4` in [`HyperbolicMain.lean`](Papers/arxiv_2104_11053/HyperbolicMain.lean) establishes the corrected component table with $F^4_{220} = \frac{1}{2}\theta_0$ and $F^4_{212} = 0$.

### 3. Trailing term of $R_{1221}$ in `\eqref{S-Rijkl}` (`main.tex`, line 939)

- **Printed statement**: Equation `\eqref{S-Rijkl}` (`main.tex`, line 939) states
  $$R_{1221} = k'\cosh 2t + 1 + \frac{1}{2}\sinh 2t\,\{g(\nabla_{e_1}\theta'^{\sharp}, e_1) + g(\nabla_{e_2}P\theta'^{\sharp}, e_1)\} + \frac{1}{2}\theta'_1\theta'_2.$$
- **Note**: Substituting $x' = e_1, y' = e_2, z' = e_2, w' = e_1$ into `\eqref{S-Rxyzw}` (`main.tex`, lines 842–858) and using `\eqref{S-hijgij}` ($h_{11} = h_{22} = \cosh 2t$, $h_{12} = -\sinh 2t$) together with $P e_1 = e_2$ in
  $$\frac{1}{4}\sinh 2t\,\{\pi_1 - \pi_2\}(e_1, e_2, e_2, \theta'^{\sharp})\,\theta'(P e_1)$$
  gives
  $$\frac{1}{4}\sinh 2t\,\bigl(2\langle e_1, \theta'^{\sharp}\rangle_g\bigr)\,\theta'(e_2) = \frac{1}{2}\sinh 2t\,\bigl(\cosh 2t\,\theta'_1 + \sinh 2t\,\theta'_2\bigr)\,\theta'_2$$
  rather than $\frac{1}{2}\theta'_1\theta'_2$. On $\mathcal{W}_0$ bases ($\theta' = 0$), both expressions collapse to $k'\cosh 2t + 1$, so Proposition 3.3, Theorem 3.4, and Corollary 3.5 are unaffected.
- **Counterexample (`erratum_S_Rijkl_counterexample` in `HyperbolicModels.lean`)**: On `HypManifold conformalParacomplex2D` (the flat $\mathcal{W}_1 \setminus \mathcal{W}_0$ space-form with $k' = 0$ and conformal factor $e^{2x_0}$) at $(t, x) = (1, (0, 0))$ with orthonormal $P$-basis $e'_1 = \frac{1}{\sqrt{2}}(e_0 + e_1)$, $e'_2 = \frac{1}{\sqrt{2}}(e_0 - e_1)$, the true sectional component is $R(e_1, e_2, e_2, e_1) = 1$, whereas the printed expression evaluates to $1 - \sinh 2 + e^{-2} \neq 1$.
- **Amended formalization**: `hypR1221` and `hyp_riemannCurvatureTensor_phiBasis` in [`HyperbolicMain.lean`](Papers/arxiv_2104_11053/HyperbolicMain.lean) prove the exact expression with $+\frac{1}{2}\sinh 2t\,(\cosh 2t\,\theta'_1 + \sinh 2t\,\theta'_2)\,\theta'_2$.

## Source & Attribution

- **Title**: *Almost paracontact almost paracomplex Riemannian manifolds as extensions of 2-dimensional space-forms*
- **Author(s)**: Mancho Manev, Veselina Tavkova
- **Copyright**: Copyright © 2021 Mancho Manev, Veselina Tavkova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.11053 (`arXiv:2104.11053v1`); Acta Mathematica Universitatis Comenianae, 2022, vol. 91, no. 1, 69-79
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, structure, intermediate computation, proposition, theorem, and corollary in Sections 1–3 of `main.tex` is formalized in full generality under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without `sorry` or external axioms.
- The 3-dimensional almost paracontact almost paracomplex Riemannian (apapR) structure is built directly on `TauCeti.Manifold.AlmostParacontactMetricStructure`, `Bundle.ContMDiffRiemannianMetric` (including `.warpedProdTangentSpace` and `.rescale`), `TauCeti.WithMetric`, and `CovariantDerivative` / `leviCivitaConnection`.
- Three minor typographical and algebraic discrepancies in `\eqref{Fi3}`, `\eqref{Fijk14}`, and `\eqref{S-Rijkl}` are documented with amended statements and compiling counterexamples in `## Formalization Notes` and [`HyperbolicModels.lean`](Papers/arxiv_2104_11053/HyperbolicModels.lean).

## Module Map

- [`Papers/arxiv_2104_11053.lean`](Papers/arxiv_2104_11053/) — root export importing all ten submodules.
- [`Preliminaries.lean`](Papers/arxiv_2104_11053/Preliminaries.lean) (Section 1) — smooth almost paracomplex Riemannian structures (`AlmostParacomplexMetricStructure`), $\mathcal{W}_0$ condition (`IsW0`), 2-dimensional space-forms (`IsSpaceForm2D`), 2-dimensional $\mathcal{W}_1$ identity (`tensorF_eq_W1_of_dim_two`, `\eqref{FW1}`), 3-dimensional apapR manifolds (`IsApapR`, `IsApapR3`, `PhiBasis3`, `exists_phiBasis3`), Lee forms `\eqref{t}`/`\eqref{t3}`, 11 basic components (`gmgComponent3D`, `sum_gmgComponent3D_eq_tensorF`, `\eqref{Fi3}`), class predicate `IsInClassSet`, curvature-like tensors `pi1`/`pi2` (`\eqref{pi12}`), and Ricci / $*$-Ricci / scalar / sectional curvature (`\eqref{rhotau}`, `\eqref{sect}`).
- [`Models2D.lean`](Papers/arxiv_2104_11053/Models2D.lean) — two concrete 2-dimensional flat ($k' = 0$) paracomplex space-forms on `EuclideanSpace ℝ (Fin 2)`: `flatParacomplex2D` ($\mathcal{W}_0$) and `conformalParacomplex2D` ($g_{\mathrm{conf}}(x) = e^{2 x_0} h_0$, in $\mathcal{W}_1 \setminus \mathcal{W}_0$).
- [`ConeExtension.lean`](Papers/arxiv_2104_11053/ConeExtension.lean) (Section 2, part 1) — warped-product cone $\mathcal{C}(\mathcal{N}) = \mathbb{R}^+ \times_t \mathcal{N}$ (`ConeMetric`, `ConeManifold`, `\eqref{C-g}`), induced apapR structure (`coneApapR`, Proposition 2.1 `coneApapR3`, `\eqref{C-str}`), Lie brackets, Levi-Civita connection (`cone_leviCivita_hor_hor`, `cone_leviCivita_xi_hor`, `cone_leviCivita_hor_xi`, `cone_leviCivita_xi_xi`, `\eqref{C-n}`), adapted $\phi$-basis `conePhiBasis` (`\eqref{C-hijgij}`), and **Theorem 2.2** (`cone_classification_F1_F5`).
- [`ConeCurvature.lean`](Papers/arxiv_2104_11053/ConeCurvature.lean) (Section 2, part 2) — cone metric Levi-Civita inner products (`cone_leviCivita_inner_eq`, `\eqref{C-n-g}`), $\phi$-frame connection (`cone_leviCivita_phiBasis`, `\eqref{C-nnij}`), basis components and Lee forms (`cone_fComp_and_leeForms`, `\eqref{C-Fijk}`, `\eqref{ta-12}`), `F^1 + F^5` decomposition (`cone_gmgComponents_F1_F5`, `\eqref{Fijk15}`), $(1,3)$- and $(0,4)$-curvature tensors (`\eqref{C-Rxyz}`, `\eqref{C-Rxyzw}`, `\eqref{C-Rijkl}`), **Theorem 2.3** (`cone_isFlat_iff`), sectional/Ricci/scalar formulas (`\eqref{C-kij}`, `\eqref{C-rhotau}`), **Theorem 2.4** (`cone_curvature_properties`), and instantiations `cone_flatParacomplex2D_instance` and `cone_conformalParacomplex2D_instance`.
- [`HyperbolicMetric.lean`](Papers/arxiv_2104_11053/HyperbolicMetric.lean) (Section 3, part 1) — hyperbolic extension manifold $\mathcal{S}(\mathcal{N}) = \mathbb{R}^+ \times \mathcal{N}$ with metric $g = dt^2 + \cosh(2t)h + \sinh(2t)\tilde{h}$ (`HypMetric`, `HypManifold`, `\eqref{S-str}`), **Proposition 3.1** (`hypApapR`, `hypApapR3`), and horizontal/vertical Lie brackets.
- [`HyperbolicExtension.lean`](Papers/arxiv_2104_11053/HyperbolicExtension.lean) (Section 3, part 2) — Levi-Civita connection (`hyp_leviCivita_hor_hor`, `hyp_leviCivita_xi_hor`, `hyp_leviCivita_hor_xi`, `hyp_leviCivita_xi_xi`, `\eqref{S-nn}`), adapted $\phi$-basis `hypPhiBasis` (`\eqref{S-hijgij}`), `F_{ijk}` and Lee-form components (`hyp_fComp_and_leeForms`, `\eqref{S-Fijk}`, `\eqref{ta-14}`), Lee-vector projection (`hyp_leeFormTheta3_hor`, `hyp_leeSharp3_hor_eq`, `\eqref{ta-ta'}`), and **Theorem 3.2** (`hyp_classification_F1_F4`).
- [`HyperbolicCurvMixed.lean`](Papers/arxiv_2104_11053/HyperbolicCurvMixed.lean) (Section 3, part 3) — smoothness of the base Lee vector field (`contMDiff_leeSharp`) and mixed curvature identities (`hyp_curvature_hor_hor_xi`, `hyp_curvature_xi_hor_hor`, `hyp_curvature_hor_xi_hor`, `hyp_curvature_xi_hor_xi`, `hyp_curvature_hor_xi_xi` from `\eqref{S-Rxyz}`).
- [`HyperbolicCurvature.lean`](Papers/arxiv_2104_11053/HyperbolicCurvature.lean) (Section 3, part 4) — horizontal curvature formula `hyp_curvature_hor_hor_hor` (`\eqref{S-Rxyz}`) and full $(0,4)$-Riemann curvature identities `hyp_riemannCurvatureTensor_eq` (`\eqref{S-Rxyzw}`).
- [`HyperbolicMain.lean`](Papers/arxiv_2104_11053/HyperbolicMain.lean) (Section 3, part 5) — para-Sasaki-like characterization (`hyp_isParaSasakian_of_isW0`, `hyp_isParaSasakian_iff`), $F = F^1 + F^4$ decomposition (`hyp_gmgComponents_F1_F4`, `\eqref{S-F1+F4}`, repaired `\eqref{Fijk14}`), $\phi$-frame connection (`hyp_leviCivita_phiBasis`, `\eqref{S-nnij}`), curvature basis table (`hypR1221`, `hypRiemannComp`, `hyp_riemannCurvatureTensor_phiBasis`, repaired `\eqref{S-Rijkl}`), sectional/Ricci/scalar formulas (`hyp_sectionalCurv_phiBasis`, `hyp_ricci_starRicci_scalar`, `\eqref{S-kij}`, `\eqref{S-rhotau}`), **Proposition 3.3** (`hyp_curvature_properties`), **Theorem 3.4** (`hyp_w0_ricci_starRicci_iff`, `hyp_f4_ricci_starRicci_iff`), and **Corollary 3.5** (`hyp_w0_scalarCurv_properties`).
- [`HyperbolicModels.lean`](Papers/arxiv_2104_11053/HyperbolicModels.lean) — instantiations `hyp_flatParacomplex2D_instance` (para-Sasaki-like in $\mathcal{F}_4$, $\tau = -2$) and `hyp_conformalParacomplex2D_instance` (strictly in $(\mathcal{F}_1 \oplus \mathcal{F}_4) \setminus (\mathcal{F}_1 \cup \mathcal{F}_4)$, refuting Theorem 3.4(2)–(3) outside $\mathcal{W}_0$), together with the three formalization notes counterexamples `erratum_Fi3_lambda_mu_counterexample`, `erratum_Fijk14_counterexample`, and `erratum_S_Rijkl_counterexample`.

## Paper-to-Lean Result Index

| Source Item | Location (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |:--- |
| `\eqref{str}`, `\eqref{t}`, `\eqref{fbasis}`, `\eqref{t3}`, `\eqref{Fi3}` | L207–370 | `IsApapR`, `IsApapR3`, `PhiBasis3`, `leeForms_phiBasis3`, `gmgComponent3D`, `sum_gmgComponent3D_eq_tensorF` |
| `\eqref{rhotau}`, `\eqref{pi12}`, `\eqref{sect}` | L431–468 | `ricci`, `starRicci`, `scalarCurv`, `starScalarCurv`, `pi1`, `pi2`, `sectionalCurv` |
| `\eqref{P-comp}`, `\eqref{FW1}` | L510–558 | `AlmostParacomplexMetricStructure`, `IsW0`, `IsSpaceForm2D`, `tensorF_eq_W1_of_dim_two` |
| Proposition 2.1, `\eqref{C-g}`, `\eqref{C-str}` | L571–588 | `ConeMetric`, `ConeManifold`, `coneApapR`, `coneApapR3` |
| `\eqref{C-n-g}`, `\eqref{C-n}`, `\eqref{C-nnij}` | L599–655 | `cone_leviCivita_inner_eq`, `cone_leviCivita_hor_hor`/`xi_hor`/`hor_xi`/`xi_xi`, `cone_leviCivita_phiBasis` |
| `\eqref{C-Rxyz}`, `\eqref{C-Rxyzw}`, `\eqref{C-Rijkl}` | L620–704 | `cone_curvature_*`, `cone_riemannCurvatureTensor_eq`, `cone_riemannCurvatureTensor_phiBasis` |
| `\eqref{C-hijgij}`, `\eqref{C-Fijk}`, `\eqref{ta-12}`, `\eqref{Fijk15}` | L644–684 | `conePhiBasis_h_components`, `cone_fComp_and_leeForms`, `cone_gmgComponents_F1_F5` |
| Theorem 2.2 | L686–696 | `cone_classification_F1_F5` |
| Theorem 2.3 | L709–711 | `cone_isFlat_iff` |
| `\eqref{C-kij}`, `\eqref{C-rhotau}`, Theorem 2.4 | L715–746 | `cone_sectionalCurv_phiBasis`, `cone_ricci_starRicci_scalar`, `cone_curvature_properties` |
| Proposition 3.1, `\eqref{S-str}` | L756–763 | `HypMetric`, `HypManifold`, `hypApapR`, `hypApapR3` |
| Para-Sasaki-like remark | L765 | `hyp_isParaSasakian_of_isW0`, `hyp_isParaSasakian_iff` |
| `\eqref{S-nn}`, `\eqref{ta-ta'}`, `\eqref{S-nnij}` | L768–887 | `hyp_leviCivita_hor_hor`/`xi_hor`/`hor_xi`/`xi_xi`, `hyp_leeSharp3_hor_eq`, `hyp_leviCivita_phiBasis` |
| `\eqref{S-Rxyz}`, `\eqref{S-Rxyzw}` | L788–866 | `hyp_curvature_*`, `hyp_riemannCurvatureTensor_eq` |
| `\eqref{S-hijgij}`, `\eqref{S-Fijk}`, `\eqref{ta-14}`, `\eqref{Fijk14}` | L871–920 | `hypPhiBasis_h_components`, `hyp_fComp_and_leeForms`, `hyp_gmgComponents_F1_F4` |
| Theorem 3.2 | L922–932 | `hyp_classification_F1_F4` |
| `\eqref{S-Rijkl}`, `\eqref{S-kij}`, `\eqref{S-rhotau}` | L935–959 | `hypR1221`, `hyp_riemannCurvatureTensor_phiBasis`, `hyp_sectionalCurv_phiBasis`, `hyp_ricci_starRicci_scalar` |
| Proposition 3.3 | L962–968 | `hyp_curvature_properties` |
| Theorem 3.4 & Remark | L972–983 | `hyp_w0_ricci_starRicci_iff`, `hyp_f4_ricci_starRicci_iff` |
| Corollary 3.5 | L990–998 | `hyp_w0_scalarCurv_properties` |
