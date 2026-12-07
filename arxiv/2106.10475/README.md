# On the Perron Solution of the Caloric Dirichlet Problem (`arXiv:2106.10475v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alessia E. Kogoj and Ermanno Lanconelli, *"On the Perron solution of the caloric Dirichlet problem: an elementary approach"*, `arXiv:2106.10475v1` (`dirichlet.tex`), published in *Journal of Evolution Equations* (DOI [`10.1007/s00028-022-00795-6`](https://doi.org/10.1007/s00028-022-00795-6)).

## Formalization Notes

Source pinned to `arXiv:2106.10475v1` (`dirichlet.tex`).

- **Theorem B.2 (`caloricPerronReg_spec` in `Regularization.lean`)**: In `dirichlet.tex` (Appendix B, Theorem B.2), the hypothesis on the doubled caloric bowl is written as $2B \subseteq \Omega$, while the definition of the Perron-type regularization $u_B$ restricts $u$ to the normal boundary $\partial_n(2B)$. Because $\partial_n(2B)$ is not contained in the open set $2B$, the formalization makes the implicit boundary inclusion explicit by assuming $2B \cup \partial_n(2B) \subseteq \Omega$ (and records the standing spatial-dimension convention $N \ge 1$ used throughout Appendix B for Pini–Watson balls). Without $\partial_n(2B) \subseteq \Omega$, conclusion (ii) ($u_B \le u$) need not hold on $\Omega = 2B$ since $u$ is not constrained on $\partial_n(2B)$.

## Source & Attribution

- **Title**: *On the Perron solution of the caloric Dirichlet problem: an elementary approach*
- **Author(s)**: Alessia E. Kogoj, Ermanno Lanconelli
- **Copyright**: Copyright © 2022 Alessia E. Kogoj, Ermanno Lanconelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.10475 (`arXiv:2106.10475v1`); DOI: https://doi.org/10.1007/s00028-022-00795-6; Journal of Evolution Equations
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and its accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Dependencies

- **Formalized Scope**: All compiled definitions, constructions, lemmas, propositions, theorems, corollaries, and remarks across Sections 1–2 and Appendices A–B of `dirichlet.tex` (`arXiv:2106.10475v1`), including the diagrammatic boundary decomposition depicted in `prova.pdf`.
- **Namespace**: All definitions and theorems reside inside `namespace Papers.arxiv_2106_10475`.
- **Canonical Upstream Carriers & Libraries**: Uses `EuclideanSpace ℝ (Fin N) × ℝ`, `MvPolynomial (Fin N ⊕ Unit) ℝ`, `Laplacian.laplacian`, `TauCeti.heatKernel`, `TauCeti.Analysis.Calculus.BumpFunction.Cutoff`, `PaperLib.Analysis.ParabolicCauchyRegularity.CaloricInterior.Weyl`, and `PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree`.

## Module Map

- `Papers/arxiv_2106_10475/Defs.lean`: Euclidean space-time `SpaceTime N`, heat operator `heatOp`, paraboloid polynomial `caloricParaboloidPoly`, linearity, translation invariance, Leibniz rule, and regularity.
- `Papers/arxiv_2106_10475/Caloric.lean`: formal adjoint `heatAdjointOp`, Green integration by parts, `IsCaloricOn`, distributional vanishing lemma, and linear space `caloricSubmodule`.
- `Papers/arxiv_2106_10475/Bowl.lean`: upward paraboloid `caloricParaboloidRegion`, caloric bowls `caloricBowl`, normal boundary `caloricNormalBoundary`, top disk `caloricBowlTop`, `caloricBowlHat`, topological basis `caloricBowlBasis`, and classical caloric maximum/minimum/uniqueness principles.
- `Papers/arxiv_2106_10475/Polynomials.lean`: multi-index caloric height `caloricHeight`, finite-dimensional spaces `caloricPolySubmodule`, algebraic heat operator `polyHeatOp`, Theorem 1.1 (`existsUnique_poly_heatOp_paraboloidPoly_mul`), and Corollary 1.2 (`existsUnique_poly_caloric_eqOn_paraboloidBoundary`).
- `Papers/arxiv_2106_10475/Convergence.lean`: Gauss–Weierstrass kernel `gaussWeierstrassKernel`, fundamental solution identity Eq. (A.1), caloric norm `caloricNorm`, caloric disks `caloricDisk`, and Theorem A.1 (`exists_smooth_caloricDisk_kernel`).
- `Papers/arxiv_2106_10475/DirectedSup.lean`: uniform-on-compacts convergence principle (Theorem A.2, `isCaloricOn_of_tendstoUniformlyOn_compact`) and up-directed supremum principle (Theorem A.3, `isCaloricOn_iSup_of_directed`).
- `Papers/arxiv_2106_10475/Solvability.lean`: Theorem 2.1 (`existsUnique_caloricBowl_dirichlet`), Remark 2.2 (`continuousOn_closure_caloricBowlSolution`), and the Appendix A lower-semicontinuous extension operator `caloricBowlLscExtension`.
- `Papers/arxiv_2106_10475/PiniWatson.lean`: Pini–Watson balls `piniWatsonBall`, Watson kernel `watsonKernel`, mean value operator `piniWatsonAverage`, integrability, linearity, and strict monotonicity.
- `Papers/arxiv_2106_10475/RadialCalculus.lean`: radial integration by parts on Euclidean balls and parabolic rescaling lemmas.
- `Papers/arxiv_2106_10475/MeanValueKernel.lean`: regularized Pini–Watson auxiliary functional `piniWatsonAuxFunctional` and exact derivative identity on `(0, 1)`.
- `Papers/arxiv_2106_10475/MeanValueLimits.lean`: boundary limits as `t → 1⁻` and `t → 0⁺`, Fubini evaluation, and unit-ball caloric mean value identity (`integral_piniWatsonBall_one_zero`).
- `Papers/arxiv_2106_10475/PiniWatsonGreen.lean`: general Green derivative identity `hasDerivAt_piniWatsonAuxFunctional_general` and nonnegativity `kernel_combination_nonneg`.
- `Papers/arxiv_2106_10475/MeanValueTheorem.lean`: parabolic dilation `parabolicDilate`, Theorem B.1 `(iii) → (i)` and `(i) → (ii)`, normalization `piniWatsonAverage_const`, and supercaloric/subcaloric functions `IsSupercaloricOn` / `IsSubcaloricOn`.
- `Papers/arxiv_2106_10475/PiniWatsonInequality.lean`: unit-ball supercaloric inequalities `piniWatsonAverage_one_zero_le_of_heatOp_nonpos` and strict `piniWatsonAverage_one_zero_lt_of_heatOp_neg`.
- `Papers/arxiv_2106_10475/MeanValue.lean`: Watson's minimum principle (`isSupercaloricOn_nonneg_of_liminf_frontier_nonneg`), constant bounds, and parabolic minimum principle on caloric bowls.
- `Papers/arxiv_2106_10475/Regularization.lean`: full three-way caloric mean value equivalence (Theorem B.1, `caloric_meanValue_tfae`) and caloric Perron-type regularization `caloricPerronReg` (Theorem B.2, `caloricPerronReg_spec`).
- `Papers/arxiv_2106_10475/SmoothSupercaloric.lean`: differential sign characterization `isSupercaloricOn_iff_heatOp_nonpos` and `isSubcaloricOn_iff_heatOp_nonneg` for $C^2$ functions.
- `Papers/arxiv_2106_10475/Perron.lean`: upper Perron class `upperPerronClass`, upper/lower Perron solutions `upperPerronSolution` and `lowerPerronSolution`, constant bounds `upperPerronSolution_bounds`, and the caloric Perron–Wiener theorem (Theorem B.3, `perronSolution_spec`).

## Source Correspondence

| # | Source Reference (`dirichlet.tex`) | Lean Declaration(s) | Module | Hypotheses | Statement Summary | Status |
|---|---|---|---|---|---|---|
| 1 | Sec. 1 (L109–110): $H$, $\mathscr{C}(\Omega)$ | `heatOp`, `IsCaloricOn`, `caloricSubmodule` | `Defs.lean`, `Caloric.lean` | Open $\Omega \subseteq \mathbb{R}^{N+1}$ | Classical heat operator $H = \Delta_x - \partial_t$ and $\mathbb{R}$-linear space of smooth caloric functions | Proved |
| 2 | Sec. 1 (L111–116): $\lvert\alpha\rvert_c$, $\mathcal{P}_m$ | `caloricHeight`, `caloricPolySubmodule`, `caloricDeg` | `Polynomials.lean` | $N, m : \mathbb{N}$ | Caloric multi-index height $\sum \alpha_i + 2\alpha_{N+1}$ and finite-dimensional space $\mathcal{P}_m$ | Proved |
| 3 | Sec. 1, Theorem 1.1 (L120–131) | `existsUnique_poly_heatOp_paraboloidPoly_mul` | `Polynomials.lean` | Arbitrary polynomial $p$ on $\mathbb{R}^{N+1}$ | Unique $q \in \mathcal{P}_m$ with $H(w q) = -H p$, where $w(x,t) = t - \lvert x\rvert^2$ | Proved |
| 4 | Sec. 1, Eqs. (1.2)–(1.3) (L126–146) | `caloricParaboloidRegion`, `eqOn_zero_caloricParaboloidRegion_of_isCaloricOn` | `Bowl.lean` | $u \in \mathscr{C}(P) \cap C(\overline{P})$, $u = 0$ on $\partial P$ | Uniqueness of caloric functions on the upward paraboloid $P = \{\lvert x\rvert^2 < t\}$ | Proved |
| 5 | Sec. 1, Corollary 1.2 (L136–146) | `existsUnique_poly_caloric_eqOn_paraboloidBoundary`, `caloricPolyHarmonicExtension` | `Polynomials.lean` | Arbitrary polynomial $p$ | Unique caloric polynomial $u_p$ matching $p$ on $\partial P$ | Proved |
| 6 | Sec. 2 (L150–167) & `prova.pdf` | `caloricBowl`, `caloricNormalBoundary`, `caloricBowlBasis`, `isTopologicalBasis_caloricBowlBasis` | `Bowl.lean` | $z_0 \in \mathbb{R}^{N+1}$, $r > 0$ | Caloric bowls $B(z_0, r)$, normal boundary $\partial_n B$, and basis property | Proved |
| 7 | Sec. 2, Max/Min Principles (L159–167) | `le_on_caloricBowl_of_heatOp_nonneg`, `ge_on_caloricBowl_of_heatOp_nonpos`, `abs_le_on_closure_caloricBowl_of_isCaloricOn` | `Bowl.lean` | $H u \ge 0$ / $H u \le 0$ / caloric on $B$ | Classical caloric maximum, minimum, and uniqueness principles on $B(z_0, r)$ | Proved |
| 8 | Sec. 2, Theorem 2.1 (L168–194) & Remark 2.2 (L196–198) | `existsUnique_caloricBowl_dirichlet`, `continuousOn_closure_caloricBowlSolution` | `Solvability.lean` | $r > 0$, $\varphi \in C(\partial_n B, \mathbb{R})$ | Unique caloric Dirichlet solution $u_\varphi^B$ on $B$, continuous on $\overline{B}$ | Proved |
| 9 | App. A, Eq. (A.1) (L209–226) | `gaussWeierstrassKernel`, `eq_neg_integral_gaussWeierstrassKernel_mul_heatOp`, `caloricNorm`, `caloricDisk` | `Convergence.lean` | $\varphi \in C_0^\infty(\mathbb{R}^{N+1})$ | Fundamental solution $\Gamma$, representation $\varphi = -\Gamma * H\varphi$, caloric norm/disks | Proved |
| 10 | App. A, Theorem A.1 (L234–251) | `exists_smooth_caloricDisk_kernel` | `Convergence.lean` | Caloric disk $D$ with $\overline{2D} \subseteq \Omega$ | Smooth interior kernel representation $u(z) = \int_{2D} K_D(z, \zeta) u(\zeta)\, d\zeta$ | Proved |
| 11 | App. A, Theorem A.2 (L260–284) | `isCaloricOn_of_tendstoUniformlyOn_compact` | `DirectedSup.lean` | Sequence $u_n \in \mathscr{C}(\Omega)$, $u_n \to u$ uniformly on compacts | Uniform-on-compacts limit of caloric functions is $C^\infty$ and caloric on $\Omega$ | Proved |
| 12 | App. A, Theorem A.3 (L293–309) | `isCaloricOn_iSup_of_directed` | `DirectedSup.lean` | Nonempty up-directed $\mathscr{F} \subseteq \mathscr{C}(\Omega)$ locally bounded above | Pointwise supremum $\sup \mathscr{F}$ is $C^\infty$ and caloric on $\Omega$ | Proved |
| 13 | App. A (L311–331): $h_f^B$ | `caloricBowlLscExtension`, `isCaloricOn_caloricBowlLscExtension`, `eqOn_normalBoundary_caloricBowlLscExtension`, `continuousOn_caloricBowlHat_caloricBowlLscExtension` | `Solvability.lean` | $f$ LSC and bounded above on $\partial_n B$ | Upper caloric envelope $h_f^B$ on $B$: caloric on $B$, equals $f$ on $\partial_n B$, continuous on $\hat{B}$ | Proved |
| 14 | App. B, Theorem B.1 (L340–364) | `piniWatsonBall`, `watsonKernel`, `piniWatsonAverage`, `caloric_meanValue_tfae` | `PiniWatson.lean`, `MeanValueTheorem.lean`, `Regularization.lean` | $N \ge 1$, open $\Omega \subseteq \mathbb{R}^{N+1}$, $u \in C(\Omega, \mathbb{R})$ (`ContinuousOn u Ω`) | Three-way equivalence of caloricity, global mean value, and asymptotic mean value | Proved |
| 15 | App. B (L366–376): $\overline{\mathscr{C}}(\Omega)$, $\underline{\mathscr{C}}(\Omega)$ | `IsSupercaloricOn`, `IsSubcaloricOn`, `isSupercaloricOn_iff_heatOp_nonpos`, `isSubcaloricOn_iff_heatOp_nonneg` | `MeanValueTheorem.lean`, `SmoothSupercaloric.lean` | $N \ge 1$, open $\Omega$, $u \in C^2(\Omega)$ | Definition of super/subcaloric functions and differential characterization $H u \le 0$ / $H u \ge 0$ | Proved |
| 16 | App. B, Theorem B.2 (L377–418) & Min. Principle | `caloricPerronReg`, `caloricPerronReg_spec`, `isSupercaloricOn_nonneg_of_liminf_frontier_nonneg` | `MeanValue.lean`, `Regularization.lean` | $N \ge 1$, bounded open $\Omega$ (Min. Principle) / open $\Omega$, $u \in \overline{\mathscr{C}}(\Omega)$ bounded above, $2B \cup \partial_n(2B) \subseteq \Omega$ (Theorem B.2) | Watson minimum principle and Perron-type regularization $u_B$ on $\Omega$ | Proved |
| 17 | App. B (L422–435): Perron classes & bounds | `upperPerronClass`, `upperPerronSolution`, `lowerPerronSolution`, `upperPerronSolution_bounds` | `Perron.lean` | $N \ge 1$, bounded open $\Omega \ne \emptyset$, $\varphi \in C(\partial\Omega)$ | Constant bounds $m \le \underline{H}_\varphi^\Omega \le \overline{H}_\varphi^\Omega \le M$ on $\Omega$ | Proved |
| 18 | App. B, Theorem B.3 (L437–446) | `isCaloricOn_upperPerronSolution`, `isCaloricOn_lowerPerronSolution`, `upperPerronSolution_eqOn_lowerPerronSolution`, `perronSolution_spec` | `Perron.lean` | $N \ge 1$, bounded open $\Omega$, $\varphi \in C(\partial\Omega)$ | Caloric Perron–Wiener theorem: $\overline{H}_\varphi^\Omega, \underline{H}_\varphi^\Omega \in \mathscr{C}(\Omega)$ and $\overline{H}_\varphi^\Omega = \underline{H}_\varphi^\Omega$ on $\Omega$ | Proved |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2106_10475
lake exe axioms --module Papers.arxiv_2106_10475
```
