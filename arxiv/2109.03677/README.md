# Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light Cone

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Fábio Nunes da Silva and Keti Tenenblat, *"Self-Similar Solutions to
the Curvature Flow and its Inverse on the 2-dimensional Light Cone"*, `arXiv:2109.03677v1`,
*Annali di Matematica Pura ed Applicata* (2022), DOI `10.1007/s10231-022-01240-8`.

## Source & Attribution

- **Title**: *Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light Cone*
- **Author(s)**: Fabio Nunes da Silva, Keti Tenenblat
- **Copyright**: Copyright © 2022 Fabio Nunes da Silva, Keti Tenenblat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03677 (`arXiv:2109.03677v1`); DOI: https://doi.org/10.1007/s10231-022-01240-8; Annali di Matematica Pura ed Applicata
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Canonical carriers**: Ambient Minkowski 3-space $\mathbb{R}_1^3$, cross product, and $Q_+^2$
  are built on `PseudoEuclidean.signedInner`, `PseudoEuclidean.signedBilinForm`,
  `PseudoEuclidean.signatureBilin 1 2 ℝ`, `PseudoEuclidean.hyperbolicQuadric 1 2 0`,
  `PseudoEuclidean.signedCross3`, `TauCeti.Manifold.IsSpacelikeVec`/`IsTimelikeVec`/`IsNullVec`,
  and `TauCeti.LinearAlgebra.BilinearForm.Isometry`; maximal ODE existence, nonautonomous Frenet
  integration, and Barbalat's lemma reuse `ODE.exists_maximalSolutionOn_open`,
  `ODE.nonautFlowGlobal`, and `ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn`.
- **Source scope (Sections 1–3)**: All compiled definitions, lemmas, propositions, theorems,
  corollaries, and remarks of Sections 1–3 (`isCurvatureFlow_const_of_isParabolaOn`, `Remark 1.1`,
  `Theorem 1.2`, `Theorem 1.3`, `Corollary 1.4`, `Theorem 1.5`, `Theorem 1.6`, `Theorem 1.7`,
  `Proposition 2.1`, `Proposition 2.2`, `Proposition 2.3`, `Remark 2.4`, `Proposition 2.5`,
  `Lemmas 2.6–2.20`, `Corollary 2.21`, `Lemmas 2.22–2.24`, `Corollary 2.25`, `Lemmas 2.26–2.29`,
  `Corollary 2.30`, `Proposition 2.31`, the explicit $D = 0$ lightlike soliton, and Section 3's
  polar-coordinate system) are formalized inside `namespace Papers.arxiv_2109_03677`.
- **Repaired statements & Section 3 plots**: Four statements (`Remark 1.1`,
  `Proposition 2.3` / `(19)`, `Lemma 2.28` / `(44)`, and `Proposition 2.31` / `(51)`)
  are formalized in sharp repaired form with all downstream dependents proved, alongside compiling
  counterexamples to the unamended statements in [`Errata.lean`](Papers/arxiv_2109_03677/Errata.lean) (see
  `## Formalization Notes`). In Section 3, the underlying polar-coordinate ODE and $D = 0$ explicit
  soliton are formalized, while the numerical *Maple* plots (`Figures 1–10`) are not rendered
  graphically.

## Module Architecture & Section Map

| Module | Source correspondence | Key Lean declarations (`Papers.arxiv_2109_03677`) |
| :--- | :--- | :--- |
| `Geometry` | Sec. 1–2 (curvature, Frenet frame) | `minkowski3Inner`, `minkowski3Cross`, `posLightCone`, `negLightCone`, `O13`, `IsPosLightConeIsometry`, `exists_posLightConeIsometry_map_eq`, `IsSpacelikeCurveOn`, `unitTangent`, `curvature`, `assocCurve`, `IsParabolaOn`, `IsEllipseOn`, `IsHyperbolaOn`, `not_periodic_of_isHyperbolaOn` |
| `FlowDuality` | Sec. 1–2 (CF/ICF, stationary parabola, `Remark 1.1`, `Prop. 2.1`) | `IsCurvatureFlow`, `IsInverseCurvatureFlow`, `isCurvatureFlow_const_of_isParabolaOn`, `IsSelfSimilarEvolution`, `IsHomothetyEvolution`, `prop_c3p1`, `frame_negAssoc`, `negAssoc_curvature_eq_inv`, `remark_c3t0` |
| `HomothetyFlows` | Sec. 1–2 (`Thm. 1.2`, `Thm. 1.3`, `Cor. 1.4`) | `thm_c3t1`, `thm_c3t1_maximal`, `thm_c3t1I`, `thm_c3t1I_maximal`, `not_periodic_of_isParabolaOn`, `periodicEllipse`, `periodicEllipse_properties`, `cor_closed` |
| `SelfSimilarFlows` | Sec. 1–2 (`Thm. 1.5`) | `IsSelfSimilarCurvatureFlowSol`, `IsSolitonCurvatureFlowSol`, `thm_c3t2`, `thm_c3t2_soliton` |
| `InverseSelfSimilarFlows` | Sec. 1–2 (`Thm. 1.6`, trivial conics) | `thm_c3t3`, `thm_c3t3_soliton`, `trivialSolutions_satisfy_eq2` |
| `OdeSystem` | Sec. 2 (ODE system, `(19)`, `Lem. 2.6`, `Lem. 2.7`, $g$) | `ssVecField`, `ssInvariant`, `setH`, `setC`, `setC_orig`, `setS`, `IsSsSolOn`, `IsMaximalSsSol`, `exists_maximalSsSol`, `lem_novo`, `IsTrivialSsSol`, `lem_tri`, `lyapG`, `antitoneOn_lyapG` |
| `OdeCorrespondence` | Sec. 2 (`Prop. 2.2`, `Prop. 2.3`, `Rem. 2.4`, `Prop. 2.5`) | `canonicalEi`, `cor_selfSimilar_reduce_to_canonicalEi`, `prop_c4p1`, `prop_c4p2`, `remark_ob1`, `icfVecField`, `IsIcfSsSolOn`, `prop_propinvers` |
| `OdeCriticalAndZeros` | Sec. 2 (`Lemmas 2.8–2.11`) | `lem_ln1`, `lem_ln2`, `lem_ln3`, `lem_ln4_i`, `lem_ln4_ii`, `lem_ln4_iii`, `lem_ln4` |
| `OdeMonotonicity` | Sec. 2 (`Lemmas 2.12–2.13`) | `lem_ln5_left`, `lem_ln5_right`, `lem_ln5`, `lem_ln6` |
| `EndpointFilters` | Endpoint filter infrastructure & time reversal | `leftEnd`, `rightEnd`, `revSsSol`, `isMaximalSsSol_rev`, `tailMono3_of_unbdd_left`, `tailMono3_of_unbdd_right` |
| `OdeBoundsAndEnds` | Sec. 2 (`Lemma 2.14`) | `lem_c41_i_left`, `lem_c41_i_right`, `lem_c41_ii_left`, `lem_c41_ii_right`, `lem_c41` |
| `OdeLimitsAndEnds` | Sec. 2 (`Lemmas 2.15–2.18`) | `lem_g2`, `lem_g3`, `lem_c40l4extra`, `lem_c40l3` |
| `SolitonAsymptotics` | Sec. 2 ($c = 0$: `Lemmas 2.19–2.20`, `Cor. 2.21`) | `lem_c40l5`, `lem_c40l8`, `cor_c3_4` |
| `NegRatioAsymptotics` | Sec. 2 ($c < 0$: `Lemmas 2.22–2.24`, `Cor. 2.25`) | `negRatioSingularPt`, `tangentH`, `ssVecFieldComplex`, `lem_c4_1l1`, `lem_c4_1l1_eigenvalue_im`, `lem_c4_1l6`, `lem_c4_1l8l14`, `cor_c5_6_9` |
| `PosRatioAsymptotics` | Sec. 2 ($c > 0$: `Lemmas 2.26–2.29`, `Cor. 2.30`) | `lem_c41l8`, `lem_c41l9`, `posRatioSaddlePt`, `tangentS`, `lem_c41ld1`, `stableSet`, `unstableSet`, `lem_c41ld7d8`, `cor_c10_11_12` |
| `MainTheorem` | Sec. 1–2 (`Theorem 1.7`) | `thm_c3t4` |
| `LightlikeSolitons` | Sec. 2–3 (`Prop. 2.31`, `(51)`, `D = 0` soliton, polar ODE) | `icfLightlikeAntideriv`, `hasDerivAt_icfLightlikeAntideriv`, `prop_c4ld1`, `explicitLightlikeSoliton`, `explicitLightlikeSoliton_properties`, `conePolarChart`, `sec3_polar_equations`, `main_theorems_nonvacuous` |
| `Errata` | Source statement counterexamples | `erratum_remark_c3t0`, `erratum_prop_c4p2_and_setC`, `erratum_lem_c41ld1`, `erratum_prop_c4ld1` |

Umbrella module: [`Papers/arxiv_2109_03677.lean`](Papers/arxiv_2109_03677/).

## Non-Vacuity & Repaired Statements

- `Papers.arxiv_2109_03677.main_theorems_nonvacuous` ([`LightlikeSolitons.lean`](Papers/arxiv_2109_03677/LightlikeSolitons.lean))
  exhibits concrete nontrivial non-conic self-similar and soliton solutions on $Q_+^2$ for every
  causal class (`e1Vec`, `e2Vec`, `e3Vec`) and ratios $c \in \{-1, 0, 1\}$, as well as the explicit
  $D = 0$ lightlike ICF/CF soliton pair `explicitLightlikeSoliton` and
  `-assocCurve explicitLightlikeSoliton`.

## Formalization Notes

Four compiled statements in the source paper (`arXiv:2109.03677v1`, DOI
`10.1007/s10231-022-01240-8`) do not hold as written under all standing hypotheses. Each is
paired below with a compiling zero-`sorry` counterexample theorem (proved under standard Lean
axioms with an explicit standing-hypothesis witness) in [`Errata.lean`](Papers/arxiv_2109_03677/Errata.lean) and a sharp
repair in the main formalization with all downstream results proved:

1. **Time sign in CF/ICF duality (`Remark 1.1`)**:
   - **Source statement**: States that $\hat{X}^t(\cdot) = \hat{X}(\cdot, t)$ solves the curvature
     flow (CF) with initial condition $X$ if and only if $-\hat{Y}(\cdot, -t)$ solves the inverse
     curvature flow (ICF) with initial condition $-Y$.
   - **Mathematical note**: Differentiating $\langle \hat{X}(u, \tau), \hat{Y}(u, \tau) \rangle = 1$
     at $\tau = t$ gives $\langle \partial_t \hat{X}(u, t), \hat{Y}(u, t) \rangle =
     -\langle \partial_t (-\hat{Y})(u, t), -\hat{X}(u, t) \rangle$. Reversing the time argument to
     $-t$ flips the sign of $\partial_t$, giving $+1/\tilde{k}$ rather than $-1/\tilde{k}$ in the
     ICF equation.
   - **Counterexample (`Papers.arxiv_2109_03677.erratum_remark_c3t0` in [`Errata.lean`](Papers/arxiv_2109_03677/Errata.lean))**:
     On $I = \mathbb{R}$ and $J = (-1/2, 1/2) \ni 0$, the homothety ellipse
     $\hat{X}(u, t) = \sqrt{1 - t}\,\mathrm{periodicEllipse}(-1/2)(u)$ satisfies every standing and
     local hypothesis of `Remark 1.1`, yet $-\hat{Y}(\cdot, -t)$ does not satisfy the ICF
     equation at $(u, t) = (0, 0)$ ($-1/2 \neq 1/2$).
   - **Repaired formalization & dependents**: `Papers.arxiv_2109_03677.remark_c3t0`
     ([`FlowDuality.lean`](Papers/arxiv_2109_03677/FlowDuality.lean)) proves the equivalence for $-\hat{Y}(\cdot, +t)$, and
     all downstream results (`thm_c3t2`, `thm_c3t3`, `thm_c3t4`) are proved.

2. **Sign hypotheses in `Proposition 2.3` and `(19)`**:
   - **Source statement**: `Proposition 2.3` assumes $(\alpha(0), \tau(0), \eta(0)) \neq (0, 0, 0)$
     and $2\alpha(0)\eta(0) + \tau^2(0) = -1$ (for $e_1 = (1,0,0)$) or $0$ (for $e_2 = (1,1,0)$) as
     an equivalence with curves on $Q_+^2$, without requiring $\alpha(0) < 0$ (for $e_1$) or
     $\alpha(0) \le 0, \eta(0) \ge 0$ (for $e_2$). Similarly, `(19)` defines
     $C = \{(\alpha, \tau, \eta) \neq 0 \mid 2\alpha\eta + \tau^2 = 0,\ \alpha \le 0\}$ (`setC_orig`),
     omitting $\eta \ge 0$.
   - **Mathematical note**: For any spacelike curve $X : I \to Q_+^2$ with associated curve
     $Y : I \to Q_-^2$, $\alpha(s) = \langle X(s), e_1 \rangle = -x_1(s) < 0$ and
     $\eta(s) = -y_1(s) > 0$, while $\alpha(s) = \langle X(s), e_2 \rangle \le 0$ and
     $\eta(s) = \langle Y(s), e_2 \rangle \ge 0$ (as noted in `Remark 2.4`). Without these sign
     conditions, solutions of the ODE system need not correspond to curves on $Q_+^2$, and
     `setC_orig` is not forward-invariant under the ODE flow.
   - **Counterexample (`Papers.arxiv_2109_03677.erratum_prop_c4p2_and_setC` in [`Errata.lean`](Papers/arxiv_2109_03677/Errata.lean))**:
     Exhibits constant solutions $\psi_1(s) \equiv (1, 0, -1/2)$ ($a = 1, c = -1/2$) and
     $\psi_2(s) \equiv (1, 0, 0)$ ($a = 1, c = 0$) satisfying all unamended hypotheses of
     `Proposition 2.3` with no corresponding $Q_+^2$-curve, and exhibits
     $q_0 = (0, 0, -1) \in \mathrm{setC\_orig}$ whose maximal ODE solution ($a = 1, c = 0$)
     exits `setC_orig` for small $s > 0$.
   - **Repaired formalization & dependents**: `Papers.arxiv_2109_03677.setC`
     ([`OdeSystem.lean`](Papers/arxiv_2109_03677/OdeSystem.lean)) adds $\eta \ge 0$, `Papers.arxiv_2109_03677.prop_c4p2`
     ([`OdeCorrespondence.lean`](Papers/arxiv_2109_03677/OdeCorrespondence.lean)) assumes $\psi(0) \in H, C, S$ for
     $e_1, e_2, e_3$ respectively, and all downstream ODE, asymptotic, and classification results
     (`lem_novo` through `thm_c3t4`) are proved.

3. **Eigenvalue signs in `Lemma 2.28` and `(44)`**:
   - **Source statement**: For $a, c > 0$ and $p = (-1/\sqrt{2c}, 0, -c/\sqrt{2c}) \in S$, equation
     `(44)` lists the eigenvalues of $d\Phi_p|_{T_p S}$ as
     $(a \pm \sqrt{a^2 + 16c^2})/(2\sqrt{2c})$ and those of $d\Phi_{-p}|_{T_{-p} S}$ as
     $(-a \pm \sqrt{a^2 + 16c^2})/(2\sqrt{2c})$.
   - **Mathematical note**: From
     $d\Phi_{\pm p}(w_1, w_2, -c w_1) = (w_2, c w_1 \mp (a/\sqrt{2c}) w_2 - (-c w_1), -c w_2)$, the
     characteristic equation on $T_{\pm p} S$ is $\lambda^2 \pm (a/\sqrt{2c})\lambda - 2c = 0$, whose
     roots are $(-a \pm \sqrt{a^2 + 16c^2})/(2\sqrt{2c})$ at $+p$ and
     $(+a \pm \sqrt{a^2 + 16c^2})/(2\sqrt{2c})$ at $-p$.
   - **Counterexample (`Papers.arxiv_2109_03677.erratum_lem_c41ld1` in [`Errata.lean`](Papers/arxiv_2109_03677/Errata.lean))**:
     At $a = 1, c = 1/2$, proves that $p = (-1, 0, -1/2) \in S$ and $-p \in S$ are equilibria of
     the ODE system, while none of $(1 \pm \sqrt{5})/2$ is an eigenvalue of $d\Phi_p|_{T_p S}$ and
     none of $(-1 \pm \sqrt{5})/2$ is an eigenvalue of $d\Phi_{-p}|_{T_{-p} S}$.
   - **Repaired formalization & dependents**: `Papers.arxiv_2109_03677.lem_c41ld1`
     ([`PosRatioAsymptotics.lean`](Papers/arxiv_2109_03677/PosRatioAsymptotics.lean)) proves the corrected eigenvalues, and
     all downstream results (`lem_c41ld7d8`, `cor_c10_11_12`, `thm_c3t4`) are proved.

4. **Sign in $\tilde{y}_3$ and $-a$ factor in `Proposition 2.31` and `(51)`**:
   - **Source statement**: First, `Proposition 2.31` writes
     $\tilde{y}_3(s) = (\tilde{\eta}(s)\tilde{x}_3(s) - \tilde{\tau}(s))/\tilde{\alpha}(s)$ while the
     proof fixes $\tilde{T} = \tilde{X} \times \tilde{Y}$ (and itself derives
     $\tilde{\alpha}\tilde{y}_3 = \tilde{\eta}\tilde{x}_3 + \tilde{\tau}$). Second, the statement
     expresses $\tilde{x}_3(s)$ in terms of the $r$-antiderivative
     `icfLightlikeAntideriv D (\tilde{\eta}(s))` of `(51)` without the Jacobian factor $-a$ arising
     from $r'(s) = \tilde{\eta}'(s) = -1/a$.
   - **Counterexample (`Papers.arxiv_2109_03677.erratum_prop_c4ld1` in [`Errata.lean`](Papers/arxiv_2109_03677/Errata.lean))**:
     Along `explicitLightlikeSoliton` ($a = 1, c = 0$, $\tilde{T} = \tilde{X} \times \tilde{Y}$),
     $(\tilde{\eta}(0)\tilde{x}_3(0) - \tilde{\tau}(0))/\tilde{\alpha}(0) = -3/2 \neq -15/2 =
     \tilde{y}_3(0)$. Moreover, at $a = 2, D = 1, \tilde{\eta}_0 = 1$,
     $\frac{d}{ds}\,\mathrm{icfLightlikeAntideriv}(1, 1 - s/2)|_{s=0} = -1/8 \neq 1/4 =
     (1^{3/2} + 1)^{-2}$, and at $a = 1, c = 0, D = 1$ omitting the $-a$ factor violates
     $\tilde{x}_3'(0) + (2\tilde{\eta}(0)/\tilde{\tau}(0))\tilde{x}_3(0) = -1$ for every $C \in \mathbb{R}$
     (evaluating to $+1$).
   - **Repaired formalization**: `Papers.arxiv_2109_03677.hasDerivAt_icfLightlikeAntideriv` and
     `Papers.arxiv_2109_03677.prop_c4ld1` ([`LightlikeSolitons.lean`](Papers/arxiv_2109_03677/LightlikeSolitons.lean)).
