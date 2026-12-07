# Approximation and Quadrature by Weighted Least Squares Polynomials on the Sphere

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wanting Lu and Heping Wang, *"Approximation and quadrature by weighted least squares polynomials on the sphere"* (`arXiv:2101.03658`, `math.NA`, 2021), exported through [`Papers/arxiv_2101_03658.lean`](Papers/arxiv_2101_03658/) in `namespace Papers.arxiv_2101_03658`.

## Source & Attribution

- **Title**: *Approximation and quadrature by weighted least squares polynomials on the sphere*
- **Author(s)**: Wanting Lu, Heping Wang
- **Copyright**: Copyright © 2021 Wanting Lu, Heping Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03658 (`arXiv:2101.03658v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms**: Every theorem in this formalization is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Canonical carriers**: Built directly over the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`, normalized uniform surface measure `TauCeti.Probability.uniformSphereMeasure`, spherical harmonics (`PaperLib.Analysis.MvPolynomial.SphericalHarmonic`, `ZonalHarmonicGeneral`, `SphereSobolev`, `GegenbauerBounds`), Gegenbauer polynomials (`PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical`, `GegenbauerKernel`), spherical coverings and Voronoi bounds (`PaperLib.Geometry.Sphere`), orthogonal Haar measure (`PaperLib.MeasureTheory.Group.OrthogonalHaar`), Riemannian Laplacian/volume on the sphere (`PaperLib.Geometry.Riemannian.SphereLaplacian`), weighted least squares / hyperinterpolation (`PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.Approximation`, `SphericalQuadrature.Hyperinterpolation`), Rayleigh matrix bounds (`PaperLib.Analysis.Matrix.RayleighBound`), and information radius (`PaperLib.NumericalAnalysis.OptimalRecovery.InformationRadius`).
- **Discrepancy repaired in Lemma 3.1**: The literal statement of Lemma 3.1 (`main.tex:803-816`, ``) asserts a constant $C > 0$ depending only on $d$ and $q$, omitting dependence on $p_0$. The literal $p_0$-independent statement is disproved at $d = 2, q = 2$ by `Papers.arxiv_2101_03658.not_literal_lemma_3_1_at_dim_two` and `Papers.arxiv_2101_03658.literal_lemma_3_1_false` (`DaiCounterexample.lean`), and the repaired inequality with $C = C(d, p_0, q) > 0$ is proved unconditionally in `DaiSampling.lean` (`dai_sampling_ineq`, `dai_sampling_ineq_fin`). Because Theorem 1.2 applies Lemma 3.1 strictly at $p_0 = q = 2$, every downstream theorem holds unconditionally. See [Formalization Notes](#formalization-notes).
- **Open conjecture in Remark 1.5**: The authors' conjectured uniform Lebesgue-constant upper bound $\|L_n\| \ll n^{(d-1)/2}$ for general MZ families (`main.tex:478-480`) is formalized explicitly as the `Prop` predicate `Papers.arxiv_2101_03658.WLSUniformLebesgueConjecture` (`LebesgueConst.lean`), alongside conditional corollary `theorem_1_4_of_conjecture`. The sharp $\kappa = 1$ hyperinterpolation case $\|L_n\| \asymp n^{(d-1)/2}$ is proved unconditionally (`remark_1_5_hyperinterpolation`).
- **Minor source typos noted**: In `main.tex:389, 432, 437, 868`, the parameter $\sigma$ is occasionally printed as $s$; `main.tex:907` prints $\|f\|_2^2$ and $\|f\|_{(n)}^2$ for the infimand $\|p\|_2^2, \|p\|_{(n)}^2$; and `main.tex:662, 674, 680, 698, 700, 706` print $D$ for $D_n$. The formalization uses the intended mathematical objects consistently throughout.

## Module Map

| Module | Source Sections & Results Covered | Key Public Declarations |
| :--- | :--- | :--- |
| [`SphericalPoly.lean`](Papers/arxiv_2101_03658/SphericalPoly.lean) | §1, §2.1: $\Pi_n^d$, $d_n$, $S_n$, $E_n$, addition theorem, telescoping $C_n^{\lambda+1} + C_{n-1}^{\lambda+1}$, `(2.01)` | `Sphere`, `sphereMeasure`, `spherePolySubmodule`, `reproducingKernel`, `reproducingKernel_eq_gegenbauer_succ_add`, `reproducingKernel_diag_bounds`, `sphereProjCont`, `sphereProjOp` |
| [`SphereSobolevPaper.lean`](Papers/arxiv_2101_03658/SphereSobolevPaper.lean) | §2.1: $H^\sigma(\mathbb{S}^d)$, `(2.1)`, $H^\sigma \hookrightarrow C(\mathbb{S}^d)$, $K_\sigma$, dyadic slices $A_k f$, `(3.2)` | `HasSobolev`, `sobolevNorm`, `sobolevInner`, `norm_sub_sphereProjLp_le_sobolevNorm`, `sobolevToCont`, `sobolevRKHSKernel`, `dyadicPieceCont`, `norm_toLp_dyadicPieceCont_le`, `hasSum_dyadicPieceCont_sub` |
| [`DaiCounterexample.lean`](Papers/arxiv_2101_03658/DaiCounterexample.lean) | §3 Lemma 3.1 (``, `main.tex:803-816`): disproof of literal $p_0$-independent statement | `not_literal_lemma_3_1_at_dim_two`, `literal_lemma_3_1_false` |
| [`DaiSampling.lean`](Papers/arxiv_2101_03658/DaiSampling.lean) | §3 Lemma 3.1 repaired (`0 < p_0, q < \infty`, `C(d, p_0, q)`) | `local_discrete_measure_bound`, `maximal_separated_cover`, `exists_shell_card_bound`, `dai_sampling_ineq`, `dai_sampling_ineq_fin` |
| [`MZFamily.lean`](Papers/arxiv_2101_03658/MZFamily.lean) | §1 Def 1.1 (`(1.2)`), `(3.12)`, §2.3 (`(1.3)`, `(2.20)`–`(2.22)`), discrete ONB | `IsMZLayer`, `MZFamily`, `MZFamily.condNumber`, `IsMZLayer.sum_weights_bounds`, `discreteInner`, `discreteNormSq`, `wlsPoly`, `discreteKernel`, `exists_discreteOnb` |
| [`WLSFrameQuad.lean`](Papers/arxiv_2101_03658/WLSFrameQuad.lean) | §1, §2.4 (`(2.23)`–`(2.25)`), §2.5 ($\kappa = 1$ hyperinterpolation equivalence) | `wlsOp`, `exists_norm_wlsOp_eq`, `norm_wlsOp_eq`, `frameOp`, `dualFrameElem`, `lsQuadrature`, `abs_integral_sub_lsQuadrature_le`, `hyperinterpOp`, `wlsPoly_eq_hyperinterpOp_of_condNumber_one` |
| [`SphereRotDeriv.lean`](Papers/arxiv_2101_03658/SphereRotDeriv.lean) | §§1, 2.2 support: $D_{ij}$, $L^2$ Bernstein inequality, great-circle FTC bound | `rotDerivPoly`, `rotEquiv`, `sphereL2NormSq_rotDerivPoly_le`, `greatCircle_ftc_sq` |
| [`MZExistence.lean`](Papers/arxiv_2101_03658/MZExistence.lean) | §1 (`main.tex:283-285`), §1 Remark 1.3 (`main.tex:430`), §2.2 (`main.tex:587-620`) | `IsFeketePoints`, `exists_isFeketePoints`, `meshNorm`, `IsUniformlySeparated`, `exists_mzLayer_card_asymptotic`, `exists_mzFamily`, `exists_mzFamily_card_asymptotic` |
| [`SobolevLowerBound.lean`](Papers/arxiv_2101_03658/SobolevLowerBound.lean) | §1 Remark 1.3 (`(1.6)` lower-bound mechanism) | `helmholtzOp`, `sobolevNormSq_two_mul_of_contMDiff`, `sobolevNorm_le_rpow_mul_rpow`, `exists_missed_sobolev_witness`, `exists_missed_sobolev_witness_fin_two` |
| [`SphereProjLebesgue.lean`](Papers/arxiv_2101_03658/SphereProjLebesgue.lean) | §3 (`main.tex:900-903`): kernel decay, Marcinkiewicz–Berman bound, $\|S_n\| \asymp n^{(d-1)/2}$ | `abs_reproducingKernel_cos_le`, `IsSpherePolyProj`, `norm_sphereProjOp_le_of_isSpherePolyProj`, `norm_sphereProjOp_eq_integral_abs_reproducingKernel`, `norm_sphereProjOp_bounds`, `norm_sphereProjOp_bounds_pos` |
| [`SobolevApprox.lean`](Papers/arxiv_2101_03658/SobolevApprox.lean) | §3 (`(3.1)`, Remark 3.2), §1 Theorem 1.2 (`(1.4)`–`(1.5)`), §1 Remark 1.3 (`(1.6)`) | `samplingMatrix`, `IsMZLayer.sphereL2NormSq_proj_sub_wlsPoly_le`, `theorem_1_2`, `theorem_1_2_nonempty`, `sobolevUnitBall`, `samplingNumber`, `optQuadError`, `samplingNumber_bounds`, `optQuadError_bounds`, `wls_asymptotically_optimal`, `wls_asymptotically_optimal_nonempty` |
| [`LebesgueConst.lean`](Papers/arxiv_2101_03658/LebesgueConst.lean) | §3 (`(3.10)`–`(3.11)`, Dunkl–Xu Thm 3.5.6), §1 Theorem 1.4, Remarks 1.5 & 1.6 | `christoffelL2`, `christoffelDiscrete`, `christoffelL2_eq_inv_reproducingKernel`, `IsMZLayer.christoffelDiscrete_eq_inv_discreteKernel`, `theorem_1_4`, `theorem_1_4_mzFamily`, `remark_1_5_hyperinterpolation`, `WLSUniformLebesgueConjecture`, `bestUniformApprox`, `remark_1_6`, `crossPolytope_isMZLayer`, `theorem_1_4_nonempty`, `remark_1_5_hyperinterpolation_nonempty`, `remark_1_6_nonempty` |

## Formalization Notes

Formalization notes for Wanting Lu and Heping Wang, *"Approximation and quadrature by weighted least squares polynomials on the sphere"* (`arXiv:2101.03658`, `main.tex`).

### 1. Lemma 3.1 (``, `main.tex:803-816`) — Statement Discrepancy and Sharp Repair

* **Compiled source claim**: For any finite set $\Gamma \subset \mathbb{S}^d$, positive weights $\{\mu_\omega : \omega \in \Gamma\}$, $0 < p_0 < \infty$, integer $N \ge 1$, and constant $C_1$ satisfying
  $$\sum_{\omega \in \Gamma} \mu_\omega |f(\omega)|^{p_0} \le C_1 \int_{\mathbb{S}^d} |f(x)|^{p_0}\,d\sigma(x) \qquad \forall f \in \Pi_N^d,$$
  Lemma 3.1 (citing [D2, Theorem 2.1], F. Dai, *Proc. Amer. Math. Soc.* 134(10), 2006, 2931–2941) asserts that for any $0 < q < \infty$, $M \ge N$, and $f \in \Pi_M^d$,
  $$\sum_{\omega \in \Gamma} \mu_\omega |f(\omega)|^q \le C C_1 \left(\frac{M}{N}\right)^d \int_{\mathbb{S}^d} |f(y)|^q\,d\sigma(y),$$
  with the qualification *"where $C > 0$ depends only on $d$ and $q$"*, omitting the dependence of $C$ on $p_0$. (In Dai [D2, Theorem 2.1], the constant depends on $d$, $p_0$, and $q$.)
* **Refutation of the literal $p_0$-independent statement**: Given any proposed constant $C > 0$ independent of $p_0$, take $d = 2$, $q = 2$, $\Gamma = \{e_0\}$ with weight $\mu_{e_0} = 1$, $C_1 = 2$, and $N = M = \lceil 2C \rceil \ge 1$. Because every nonzero spherical polynomial $p \in \Pi_N^2$ vanishes on a finite set along almost every great circle (verified via Weierstrass substitution $s = \tan(t/2)$) and therefore vanishes only on a $\sigma$-null set, compactness of the unit sphere of $\Pi_N^2$ yields an exponent $p_0 > 0$ such that
  $$|p(e_0)|^{p_0} \le 2 \int_{\mathbb{S}^2} |p(x)|^{p_0}\,d\sigma(x) \qquad \forall p \in \Pi_N^2.$$
  Evaluating at $f = E_N(e_0, \cdot) \in \Pi_N^2$ gives $|f(e_0)|^2 = d_N^2 > 2 C d_N = 2 C \int_{\mathbb{S}^2} |f(y)|^2\,d\sigma(y)$, contradicting the literal bound.
  * Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`DaiCounterexample.lean`](Papers/arxiv_2101_03658/DaiCounterexample.lean):
    * `Papers.arxiv_2101_03658.not_literal_lemma_3_1_at_dim_two`
    * `Papers.arxiv_2101_03658.literal_lemma_3_1_false`
* **Sharp repair and downstream impact**: Allowing the constant $C = C(d, p_0, q) > 0$ to depend on $d$, $p_0$, and $q$ makes the inequality true for all $d \ge 2$, $0 < p_0, q < \infty$, and $1 \le N \le M$. This repaired theorem is proved unconditionally in [`DaiSampling.lean`](Papers/arxiv_2101_03658/DaiSampling.lean):
  * `Papers.arxiv_2101_03658.dai_sampling_ineq`
  * `Papers.arxiv_2101_03658.dai_sampling_ineq_fin`
  Because Theorem 1.2 (`main.tex:877`) applies Lemma 3.1 strictly at $p_0 = q = 2$, all downstream approximation and quadrature results in the paper hold unconditionally.
