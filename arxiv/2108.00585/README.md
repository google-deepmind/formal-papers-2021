# Explicit Solving of the System of Natural PDEs of Minimal Lorentz Surfaces in $\mathbb R^4_2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2108.00585v1` (`main.tex`).

## Formalization Notes

### 1. Proposition 6.2 (converse) — missing Type III sign-ordering condition (`main.tex:857-858`, ``)

- **Compiled claim (`arXiv:2108.00585v1`)**: The converse of Proposition 6.2 asserts that if $(g_i, h_i)$ ($i = 1, 2$) are any two pairs of smooth real functions satisfying `(6.6)` (`IsCanWeierstrassQuad`, namely $g_1' h_1' \neq 0$, $g_2' h_2' \neq 0$, $g_1 \neq g_2$, $h_1 \neq h_2$), then there exists a minimal Lorentz surface of general type in $\mathbb{R}^4_2$ parametrized by **canonical isotropic coordinates** (Definition 3.4, requiring $(\alpha_1'')^2 = 1$ and $(\alpha_2'')^2 = -1$ for Type III surfaces) and having canonical Weierstrass representation `(6.5)` expressed by the given functions $(g_i, h_i)$.
- **Note**: By `(5.11)`–`(5.12)`, the curves $\alpha_i$ defined by `(6.5)` satisfy $(\alpha_i'')^2 = \mathrm{sgn}(g_i' h_i')$. When $g_1' h_1' < 0 < g_2' h_2'$, any curve pair realizing `(6.5)` with $(g_1, h_1, g_2, h_2)$ has $(\alpha_1'')^2 = -1$ and $(\alpha_2'')^2 = 1$, which violates Definition 3.4 (and equivalently $(\Phi')^2 = -\mathbf{j} \notin \{1, -1, \mathbf{j}\}$ violates Definition 3.3).
- **Formalized counterexample**: `Papers.arxiv_2108_00585.prop6_2_converse_counterexample` (`Papers/arxiv_2108_00585/WeierstrassCurvatureBridge.lean`) proves under standard Lean axioms that on $I_1 = (1, 2)$ and $I_2 = (0, 1)$, the smooth quadruple $g_1(t) = 2t$, $h_1(t) = -t$, $g_2(t) = t$, $h_2(t) = 2t$ satisfies `IsCanWeierstrassQuad`, yet no curve pair $(\alpha_1, \alpha_2)$ realizing `(6.5)` with these functions satisfies `IsCanonicalIsotropicOn` or `IsCanonicalIsothermalAt` at the interior point $(1, 1/2) \in \mathrm{isotropDiamond}\,I_1\,I_2$.
- **Adjusted formulation & downstream impact**: Adding the sign-ordering condition $g_1'(t_1) h_1'(t_1) < 0 \implies g_2'(t_2) h_2'(t_2) < 0$ (ruling out the reversed Type III case $g_1' h_1' < 0 < g_2' h_2'$, which mirrors the forward statement's Type III clause at `main.tex:855`) makes the converse of Proposition 6.2 hold (`Papers.arxiv_2108_00585.exists_minimalSurface_of_canWeierstrass` and `exists_minimalSurface_of_canWeierstrass_natParam`). Because replacing $(g_i, h_i)$ by $(g_i, -h_i)$ flips the signs of both $g_1' h_1'$ and $g_2' h_2'$ while leaving `(6.9)` (`canWeierstrassK`, `canWeierstrassKappa`) invariant (`canWeierstrassK_neg_h`, `canWeierstrassKappa_neg_h`), all downstream results — including Theorems 4.2, 7.1, and 7.2 — hold unconditionally without this ordering hypothesis.

## Source & Attribution

- **Title**: *Explicit Solving of the System of Natural PDEs of Minimal Lorentz Surfaces in $\mathbb R^4_2$*
- **Author(s)**: Krasimir Kanchev, Ognian Kassabov, Velichka Milousheva
- **Copyright**: Copyright © 2021 Krasimir Kanchev, Ognian Kassabov, Velichka Milousheva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.00585 (`arXiv:2108.00585v1`); arXiv math.DG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, theorems, remarks, and explicit Enneper-type examples from §§2–7 of
`arXiv:2108.00585v1` are formalized inside `namespace Papers.arxiv_2108_00585` and verified
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms
or external conjectures. The formalization builds directly on canonical geometric and algebraic
structures from Mathlib, TauCeti (`TauCeti.realCliffordForm 2 2`, `TauCeti.LinearAlgebra.CliffordAlgebra.Spin`),
and PaperLib (`SplitComplex ℝ`, `PseudoEuclidean.signedInner`, `PseudoEuclidean.IsPseudoOrthonormalFrame`,
`PseudoEuclidean.surfaceGaussianCurvature`).

## Module Map

- `Papers/arxiv_2108_00585.lean` — Top-level module re-exporting all 12 submodules.
- `Papers/arxiv_2108_00585/SpinorAction.lean` — Neutral pseudo-Euclidean metric on `ℝ⁴₂` (§2),
  $2 \times 2$ matrix correspondence `(5.5)`, spinor homomorphism $\mathrm{SL}(2, \mathbb R)^2 \to \mathbf{SO}^+(2,2,\mathbb R)$
  `(5.6)`, kernel `{(I, I), (-I, -I)}`, surjectivity onto `SO⁺(2,2,ℝ)` and `SO(2,2,ℝ)`, and the
  simultaneous orientation lemma for Remark 5.1.
- `Papers/arxiv_2108_00585/Preliminaries.lean` — Isothermal and isotropic coordinates `(2.3)`,
  hyperbolic Laplacian identity $\Delta^h x = 2 E H$, hyperbolic harmonic splitting `(2.1)`–`(2.2)`,
  nondegenerate null curves `(2.4)`, and natural (pseudo-arc-length) parametrizations `(2.5)`.
- `Papers/arxiv_2108_00585/CanonicalCoordinates.lean` — Split-complex (double) numbers
  `𝔻 = SplitComplex ℝ`, null basis `(2.6)`, generalized Gauss map $\Phi = x_u + j x_v$ `(2.7)`–`(2.8)`,
  Types I–III classification (Definitions 3.1–3.2), canonical coordinates (Definitions 3.3–3.4,
  Proposition 3.1), local existence, and $O(2,2,\mathbb R)$ affine invariance.
- `Papers/arxiv_2108_00585/NullCurveWeierstrass.lean` — Weierstrass representation of null curves
  (Proposition 5.1, Remark 5.1), Möbius transformation theorem under `SO(2,2,ℝ)` (Theorem 5.2),
  nondegeneracy criterion `4 f² g' h' ≠ 0` (Proposition 5.3), natural-parameter Weierstrass
  representation (Proposition 5.4, Remark 5.2), and Enneper-type null curves (Example 5.1).
- `Papers/arxiv_2108_00585/LiouvilleSolver.lean` — Local smooth existence and Grönwall uniqueness
  for second-order linear ODEs $y'' + q y = 0$, local Liouville PDE solver for
  $\partial_{t_1}\partial_{t_2}\ln|G| = -2 G$, and Möbius cross-ratio rigidity (`liouvilleFrac_eq_iff_mobius`).
- `Papers/arxiv_2108_00585/Invariants.lean` — Induced tangent/normal connections, shape operator,
  adapted right-oriented pseudo-orthonormal moving frames, Gauss and Ricci equations, and Gaussian and
  normal curvatures `(gaussCurvature, normalCurvature)` (§4).
- `Papers/arxiv_2108_00585/SurfaceWeierstrass.lean` — Gram-minor and determinant identities, general
  and canonical Weierstrass representations of minimal Lorentz surfaces (Theorem 6.1, Proposition 6.2,
  equations `(6.1)`–`(6.10)`), and construction of the Enneper-type surfaces `enneperSurface1`,
  `enneperSurface2`, and `enneperSurface3` (Examples 6.1–6.3).
- `Papers/arxiv_2108_00585/NaturalSystemDecoupling.lean` — Natural PDE system `(4.3)`
  (`IsNaturalSystemSolutionOn`), isotropic-coordinate decoupling into twin Liouville PDEs, local
  quadruple extraction, Möbius uniqueness, and verification of the rational Enneper PDE solutions
  (Examples 7.1–7.2).
- `Papers/arxiv_2108_00585/CurvatureFormulas.lean` — Split-complex Gauss map curvature formulas
  `(4.1)`, null-curve curvature formulas `(4.2)`, curvature characterization of Types I–III
  (Proposition 4.1), and $O(2,2,\mathbb R)$ transformation laws.
- `Papers/arxiv_2108_00585/WeierstrassCurvatureBridge.lean` — Equivalence between geometric
  `gaussCurvature` / `normalCurvature` and `(6.4)` / `(6.9)`, forward direction of Theorem 4.2,
  proper `SO(2,2,ℝ)` affine invariance, and the Proposition 6.2 converse sign-ordering
  counterexample `prop6_2_converse_counterexample` (see `## Formalization Notes`).
- `Papers/arxiv_2108_00585/NaturalEquations.lean` — Local `SO(2,2,ℝ)` curvature rigidity,
  converse Type I/II and Type III existence-and-uniqueness theorems, and full Theorem 4.2
  (`theorem4_2_naturalEquations`).
- `Papers/arxiv_2108_00585/ExplicitSolutionsExamples.lean` — Explicit general solution of the
  natural PDE system (Theorem 7.1, `theorem7_1_explicitGeneralSolution`), Möbius equivalence of
  generating quadruples (Theorem 7.2, `theorem7_2_sameSolution_iff_mobius`), geometric curvature
  identities for Enneper Examples 6.1–6.3 and 7.1–7.2, and `enneper_joint_domain_nonvacuity`.

## Source Correspondence

| Source Reference (`main.tex`) | Primary Lean Declarations |
|:--- |:--- |
| §2 (`r42Inner`, `(2.1)`–`(2.8)`) | `r42Inner`, `hypLaplacian_eq_two_mul_coeffE_smul_meanCurvatureVec`, `exists_isoSplitting_on_isotropDiamond`, `exists_natParam_reparam`, `gaussPhi` |
| §3 (Defs 3.1–3.4, Prop 3.1) | `IsGeneralTypeAt`, `IsFirstTypeAt`, `IsSecondTypeAt`, `IsThirdTypeAt`, `IsCanonicalIsothermalAt`, `isCanonicalIsothermal_iff_isCanonicalIsotropic` |
| §4 (`(4.1)`–`(4.2)`, Prop 4.1) | `gaussCurvature_eq_gaussPhi`, `normalCurvature_eq_gaussPhi`, `gaussCurvature_isoSplitting`, `normalCurvature_isoSplitting`, `isGeneralTypeAt_iff_curvatures` |
| §4 (`(4.3)`, Thm 4.2) | `IsNaturalSystemSolutionOn`, `exists_isSO22_r42Affine_of_eq_curvatures`, `theorem4_2_naturalEquations` |
| §5 (Prop 5.1, Rem 5.1, Thm 5.2) | `existsUnique_weierstrass_of_nullCurve`, `exists_isSO22Plus_deriv_sub_ne_zero_pair_nhds`, `isSO22_iff_mobius_weierstrass` |
| §5 (Props 5.3–5.4, Rem 5.2, Ex 5.1) | `nondegenerate_weierstrass_iff_on`, `existsUnique_natParam_weierstrass_of_nullCurve`, `natParam_neg_omega_isSO22Plus_congruent`, `enneperNullCurve_isSO22_congruent` |
| §6 (Thm 6.1, Prop 6.2, `(6.4)`, `(6.9)`) | `existsUnique_weierstrass_of_minimalSurface`, `existsUnique_canWeierstrass_of_minimalSurface`, `exists_minimalSurface_of_canWeierstrass`, `prop6_2_converse_counterexample`, `gaussCurvature_isoSplitting_eq_canWeierstrassK`, `normalCurvature_isoSplitting_eq_canWeierstrassKappa` |
| §6–§7 (Exs 6.1–6.3, 7.1–7.2) | `enneperSurface1`, `enneperSurface2`, `enneperSurface3`, `gaussCurvature_enneperSurface1`, `gaussCurvature_enneperSurface2`, `gaussCurvature_enneperSurface3`, `enneper_joint_domain_nonvacuity` |
| §7 (Thm 7.1, Thm 7.2) | `theorem7_1_explicitGeneralSolution`, `theorem7_2_sameSolution_iff_mobius` |
