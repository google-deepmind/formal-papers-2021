# Central Configurations on the Plane with $N$ Heavy and $k$ Light Bodies

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Małgorzata Moczurad and Piotr Zgliczyński, *Central configurations on the
plane with $N$ heavy and $k$ light bodies* (`arXiv:2109.09110v1`; *Communications in Nonlinear
Science and Numerical Simulation*, 2022, 107:106533, DOI `10.1016/j.cnsns.2022.106533`).

## Formalization Notes

The notes below record boundary-case and inequality-constant discrepancies identified while
formalizing `loc-pot-main.tex` (`arXiv:2109.09110v1`), together with
the corresponding Lean counterexamples and amended statements inside
`namespace Papers.arxiv_2109_09110`.

### 1. Degenerate Axis Boundaries $a = 0$ or $b = 0$ (``, ``, ``)

- **Source locations (`arXiv:2109.09110v1`)**:
  - `loc-pot-main.tex`, Section 5, equation `(72)` `` (lines 1308–1312): states
    that adding the component equations of `(71)` `` yields $c = \sum_i \mu_i p_i = 0$.
  - `loc-pot-main.tex`, Section 5.1, Conclusion `` (lines 1341–1355): states that
    when $a \le 0$ and $b > 0$ (respectively $a > 0$ and $b \le 0$), all solutions lie on the
    $y$-axis $x_i = 0$ (respectively the $x$-axis $y_i = 0$) and there are $k!$ solutions.
  - `loc-pot-main.tex`, Section 6.1, Theorem `` (lines 1427–1431):
    states that any collinear solution of `(71)` `` with $a \ne b$ satisfies either
    $x_i = 0$ for all $i$ or $y_i = 0$ for all $i$.
- **Mathematical note**:
  Summing the $x$- and $y$-equations of `` cancels mutual gravitational forces to
  give $a \sum_i \mu_i x_i = 0$ and $b \sum_i \mu_i y_i = 0$. Deducing $\sum_i \mu_i x_i = 0$
  requires $a \ne 0$, and deducing $\sum_i \mu_i y_i = 0$ requires $b \ne 0$. At the boundary
  $a = 0, b > 0$ (note $a \ne b$), `` is invariant under uniform horizontal shifts
  $p_i \mapsto p_i + (c, 0)$ for any $c \in \mathbb{R}$, so any $y$-axis Moulton configuration
  shifted to the vertical line $x = c$ ($c \ne 0$) remains a collision-free collinear solution with
  center of mass $(c, 0) \ne (0, 0)$ and does not lie on either coordinate axis.
- **Counterexamples in Lean**:
  - `AnisotropicCC.lean`: for $k = 3$, unit-sum equal positive masses $\mu = (1/3, 1/3, 1/3)$, and
    $(a, b) = (0, 1)$, `isAnisotropicCC_verticalTranslatedTriple`,
    `barycenter_verticalTranslatedTriple_ne_zero`, `not_forall_x_eq_zero_verticalTranslatedTriple`,
    and `infinite_isAnisotropicCC_zero_one`.
  - `AnalyticalCollinearTriangle.lean`: `collinear_verticalTranslatedTriple` and
    `counterexample_collinear_zero_one` (a collinear solution at $a = 0 \ne 1 = b$ satisfying
    neither $\forall i, x_i = 0$ nor $\forall i, y_i = 0$).
- **Amended statements in Lean**:
  - `AnisotropicCC.lean`: `mul_sum_x_eq_zero_of_isAnisotropicCC`,
    `mul_sum_y_eq_zero_of_isAnisotropicCC`, and `barycenter_eq_zero_of_isAnisotropicCC` (under
    $a \ne 0$ and $b \ne 0$).
  - `AnisotropicBounds.lean`: `card_isAnisotropicCC_of_neg_pos` and
    `card_isAnisotropicCC_of_pos_neg` (exact $k!$ count in the strict regimes $a < 0 < b$ and
    $b < 0 < a$), paired with `anisotropicEquivRealProdPermZeroPos` and
    `anisotropicEquivRealProdPermPosZero` (bijection with $\mathbb{R} \times S_k$ at $a = 0 < b$
    and $b = 0 < a$).
  - `AnalyticalCollinearTriangle.lean`: `axis_parallel_of_isAnisotropicCC_collinear` (every
    collinear solution with $a \ne b$ is axis-parallel, i.e., $\forall i\, j, x_i = x_j$ or
    $\forall i\, j, y_i = y_j$) and `coord_eq_zero_of_isAnisotropicCC_collinear` (confinement to
    $x_i = 0$ or $y_i = 0$ when $a \ne 0$, $b \ne 0$, and $a \ne b$).

### 2. Equality at $n = 2$ in the Normalized Mutual-Distance Lower Bound (``)

- **Source location (`arXiv:2109.09110v1`)**:
  `loc-pot-main.tex`, Section 4.1, Theorem `` / equation `(30)`
  `` (lines 587–594): states the strict bound $r_{ij} > \frac{m_i m_j}{M R^2}$ for
  $1 \le i < j \le n$ whenever a normalized $n$-body central configuration satisfies $|q_i| \le R$
  for all $i$.
- **Mathematical note**:
  The virial identity gives $\sum_i m_i |q_i|^2 = \sum_{1 \le a < b \le n} \frac{m_a m_b}{r_{ab}}$.
  When $n \ge 3$, dropping the remaining positive pair terms yields the strict inequality
  $\frac{m_i m_j}{r_{ij}} < \sum_{a < b} \frac{m_a m_b}{r_{ab}} \le M R^2$. When $n = 2$, there is
  only one pair $\{1, 2\}$; for equal masses $m = (1/2, 1/2)$ ($M = 1$) at the normalized central
  configuration $q = ((-1/2, 0), (1/2, 0))$ with $R = 1/2$, both $r_{12}$ and $\frac{m_1 m_2}{M R^2}$
  equal $1$.
- **Counterexample in Lean**:
  `AnisotropicBounds.lean`: `not_strict_dist_lower_bound_twoBodyPrimaryConfig`.
- **Amended statements in Lean**:
  `AnisotropicBounds.lean`: `dist_ge_of_isNormalizedCC` ($r_{ij} \ge \frac{m_i m_j}{M R^2}$ for all
  $n$, matching the non-strict formulation of ``) and
  `dist_gt_of_isNormalizedCC` ($r_{ij} > \frac{m_i m_j}{M R^2}$ for all $n \ge 3$).

### 3. Eigenvalue Upper Bounds at the Triangular Equilibrium $L_4$ (``)

- **Source location (`arXiv:2109.09110v1`)**:
  `loc-pot-main.tex`, Appendix A.8, Lemma `` (lines 2717–2718 and proof
  lines 2726–2731): for positive primary masses $m_1, m_2 > 0$ normalized to $m_1 + m_2 = 1$, states
  $\sqrt{3} > \lambda_1 - \lambda_2 \ge \frac{3}{2}$ and
  $\lambda_1 < \frac{3}{2}\left(1 + \frac{1}{\sqrt{3}}\right)$.
- **Mathematical note**:
  Line 2726 writes $3 m_1^2 - 3 m_1 + 1 = 3\left((m_1 - 1/2)^2 + 1/12\right) = 1 - 3 m_1 m_2$. On
  $m_1 \in (0, 1)$, $(m_1 - 1/2)^2 + 1/12 < 1/4 + 1/12 = 1/3$, so multiplying by the outer factor
  of $3$ gives $3 m_1^2 - 3 m_1 + 1 < 1$ (rather than $< 1/3$). Consequently,
  $\lambda_1 - \lambda_2 = 3\sqrt{1 - 3 m_1 m_2}$ ranges over $[3/2, 3)$ and
  $\lambda_1 = \frac{3}{2}(1 + \sqrt{1 - 3 m_1 m_2})$ ranges over $[9/4, 3)$. The stated bounds
  $\lambda_1 - \lambda_2 < \sqrt{3}$ and $\lambda_1 < \frac{3}{2}(1 + 1/\sqrt{3})$ hold if and only
  if $1/3 < m_1 < 2/3$; at $(m_1, m_2) = (1/4, 3/4)$,
  $\lambda_1 - \lambda_2 = \frac{3\sqrt{7}}{4} > \sqrt{3}$ and
  $\lambda_1 = \frac{3}{2}\left(1 + \frac{\sqrt{7}}{4}\right) > \frac{3}{2}\left(1 + \frac{1}{\sqrt{3}}\right)$.
- **Counterexamples in Lean**:
  `LagrangePointL4.lean`: `not_l4Eigenvalue_diff_lt_sqrt_three_quarter` and
  `not_l4EigenvalueMax_lt_quarter`, together with exact range equivalences
  `l4Eigenvalue_diff_lt_sqrt_three_iff` and
  `l4EigenvalueMax_lt_three_halves_one_add_inv_sqrt_three_iff`.
- **Amended statements in Lean**:
  `LagrangePointL4.lean`: `l4Eigenvalue_diff_ge` and `l4Eigenvalue_diff_lt`
  ($\frac{3}{2} \le \lambda_1 - \lambda_2 < 3$), and `l4EigenvalueMax_ge` and `l4EigenvalueMax_lt`
  ($\frac{9}{4} \le \lambda_1 < 3$).

### 4. Localized Intermediate Proof Displays (Main Theorem Statements Unaffected)

- **Appendix A.7 (``, lines 2624–2627 of `arXiv:2109.09110v1`)**:
  In the proof of Theorem ``, lines 2624–2627 write
  $a = \frac{\mu}{4}(r^{-3} + x^{-3}) > \frac{9\mu}{4 r^3}$ and
  $b = \frac{\mu}{4}(r^{-3} + y^{-3}) > \frac{9\mu}{4 r^3}$ (carried over from the rhombus estimate
  in Appendix A.6, lines 2512–2516). At the unit-mass square $x = y = 1$, $r = \sqrt{2}$,
  $\mu_i = 1/4$, one has $a = b = \frac{1}{16}(2^{-3/2} + 1) < \frac{9}{16 \cdot 2^{3/2}} = \frac{9\mu}{4 r^3}$
  (`counterexample_rectangle_nine_div_four_bound` in `AnalyticalQuadrilaterals.lean`). Using
  $0 < x < r$ and $0 < y < r$ gives $a > \frac{\mu}{2 r^3}$ and $b > \frac{\mu}{2 r^3}$
  (`rectangle_param_gt_half`), which yields the bound $r > (\mu / (2 \min\{a, b\}))^{1/3}$ stated in
  Theorem `` (`exists_rectangle_isAnisotropicCC`).
- **Section 4.3 (``, equation `(59)`, line 1011 of `arXiv:2109.09110v1`)**:
  The displayed expression for $\partial W / \partial p_j$ writes
  $\mu_j\bigl(\frac{\partial V_{\mathrm{res}}}{\partial p}(Q_N^m, p_j) + \sum_{i \ne j} \frac{\mu_i (p_j - p_i)}{|p_j - p_i|^3}\bigr)$,
  whereas differentiating $W$ in `(57)` (matching `(4)`) gives
  $-\sum_{i \ne j} \frac{\mu_i (p_j - p_i)}{|p_j - p_i|^3}$, matching `(71)` `` in
  Section 5. Counterexample: `counterexample_ccResidual_append_light_plus_sign`; amended identity:
  `ccResidual_append_light` (`RestrictedPotential.lean`).
- **Appendix A.4 (``, line 2296 of `arXiv:2109.09110v1`)**:
  The general entry display for the difference matrix $A_{ij}$ includes an extra $-\delta_{ij}$ term
  not present in the $k = 3$ matrix on lines 2311–2314. Counterexample showing that subtracting the
  identity matrix violates both the $k = 3$ entry display and $(A - I)\Delta x = a\Delta x$ on the
  equal-mass three-body Moulton configuration:
  `counterexample_collinearDiffMatrix_sub_one_fin_three`; repaired operator and eigenvector
  equations: `collinearDiffMatrix`, `collinearDiffMatrix_fin_three_entries`,
  `collinearDiffMatrix_mulVec_consecDiff_x`, and `collinearDiffMatrix_mulVec_consecDiff_y`
  (`AnalyticalCollinearTriangle.lean`).

## Source & Attribution

- **Title**: *Central configurations on the plane with $N$ heavy and $k$ light bodies*
- **Author(s)**: Małgorzata Moczurad, Piotr Zgliczyński
- **Copyright**: Copyright © 2021 Małgorzata Moczurad, Piotr Zgliczyński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.09110 (`arXiv:2109.09110v1`); DOI: https://doi.org/10.1016/j.cnsns.2022.106533; *Communications in Nonlinear Science and Numerical Simulation* (Elsevier)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, intermediate lemmas, propositions, theorems,
conclusions, and proofs in Sections 2–6, Section 7.3.1 (light-body barycenter normalization
asymptotics), and Appendices A.1–A.8 of `loc-pot-main.tex`
(`arXiv:2109.09110v1`). Every formalized result lives inside `namespace Papers.arxiv_2109_09110`
(exported via `Papers/arxiv_2109_09110.lean`) and is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms, including Moulton's
collinear $N!$-bijection theorem for general particle count $N \ge 2$.

**Unformalized computational scope**: Section 7 (``) reports numerical box-subdivision
enumerations produced by two external C++ interval-arithmetic programs (`PGU` and `PHU`, whose
source code is external to the paper) together with floating-point midpoint comparison tables for
$(2 + 3)$- and $(2 + 4)$-body configurations near $L_4$ at $a = 3/4, b = 9/4$. Those external
interval-arithmetic computations and numerical tables are not formalized here; the analytical
results invoked in Section 7 — the $L_4$ Hessian eigenvalues $(3/4, 9/4)$ (`l4EigenvalueMin_equalMass`,
`l4EigenvalueMax_equalMass`), the $\mathcal{O}(\Theta^{2/3})$ light-barycenter shift
(`barycenter_light_sub_isBigO`, `rescaledLightCoords_sub_isBigO`), the analytical $k = 3, 4$
solutions (`isoscelesTriangle_main`, `exists_rhombus_isAnisotropicCC`,
`exists_rectangle_isAnisotropicCC`), and a concrete $(2 + 2)$-body continuation family near $L_4$
(`exists_twoPlusTwo_l4_continuation_isNonDegenerateCC`) — are formalized and proved under standard
Lean axioms.

Where boundary cases or inequality constants in `arXiv:2109.09110v1` require refinement, both
compiling counterexamples on genuine configurations and sharp amended statements are proved; see
`## Formalization Notes`.

## Main Results and Section-to-Module Mapping

| Paper section & item | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| §2 Def. 1, `(1)`–`(4)` (normalized central configurations, variational form) | `gravForce`, `ccVectorField`, `ccResidual`, `ccPotential`, `IsNormalizedCC`, `hasFDerivAt_ccPotential`, `isNormalizedCC_iff_fderiv_ccPotential_eq_zero` | `NormalizedCC.lean` |
| §3 & §3.1.1 `(5)`–`(21)` (momentum conservation, center-of-mass reduction) | `sum_gravForce_eq_zero`, `sum_planarWedge_gravForce_eq_zero`, `comLastBody`, `comExtend`, `ccVectorFieldRed`, `ccResidualRed`, `isNormalizedCC_comExtend_iff`, `sum_planarWedge_sub_comLastBody_ccResidualRed` | `NormalizedCC.lean` |
| §3.1 Def. 2 (``) & §3.1.1 Lem. 1 (``) | `IsNonDegenerateCC`, `isNonDegenerateCC_planar_iff`, `finrank_range_fderiv_ccVectorField_planar_le`, `rank_fderiv_ccVectorFieldRed`, `rank_fderiv_ccResidualRed_eq` | `NonDegenerateCC.lean` |
| §3.2–3.3 Thms. 2, 3, 5 & Rem. 4 (``, ``, ``) | `rsSubmodule`, `rsMap`, `IsReducedSystemSol`, `IsNonDegenerateRSSol`, `isNormalizedCC_of_isReducedSystemSol`, `exists_rot_perm_isNonDegenerateRSSol_of_isNonDegenerateCC`, `not_isNonDegenerateRSSol_of_eq_x`, `isNonDegenerateCC_of_isNonDegenerateRSSol` | `ReducedSystem.lean` |
| §4.1 Thms. 6–7 (``, ``) | `norm_le_of_isNormalizedCC`, `norm_le_four_of_isNormalizedCC`, `dist_ge_of_isNormalizedCC`, `dist_gt_of_isNormalizedCC`, `not_strict_dist_lower_bound_twoBodyPrimaryConfig` | `AnisotropicBounds.lean` |
| §4.2 Def. 3 (``) & §4.3 Def. 4 (``) | `restrictedPotential`, `restrictedGrad`, `restrictedHessian`, `IsRestrictedCC`, `IsNonDegenerateRestrictedCC`, `lightInteractionPotential`, `ccPotential_append`, `inducedPotential`, `IsInducedCC`, `IsNonDegenerateInducedCC`, `restrictedGradDiffQuot` | `RestrictedPotential.lean` |
| §4.2 Thm. 8 & Lems. 9–10 (``, ``, ``) | `pleiadOf`, `exists_heavy_separation_of_tendsto`, `exists_heavy_light_separation_of_tendsto`, `isNormalizedCC_and_isRestrictedCC_of_tendsto`, `isNormalizedCC_and_isRestrictedCC_of_tendsto_nhdsWithin_zero`, `exists_subseq_tendsto_isNormalizedCC_and_isRestrictedCC` | `PleiadLimits.lean` |
| §4.3 Thm. 11 (``) & §7.3.1 `(85)`–`(86)` (``) | `exists_continuation_isNonDegenerateCC`, `rescaledLightCoords`, `barycenter_light_sub_isBigO`, `rescaledLightCoords_sub_isBigO` | `Continuation.lean` |
| §5 Def. 5 (``, ``), diagonalization & §5.1 / App. A.1 Lem. 12 (``) | `exists_planarRot_isInducedCC_iff_isAnisotropicCC`, `anisotropicPotential`, `IsAnisotropicCC`, `barycenter_eq_zero_of_isAnisotropicCC`, `anisotropic_moment_x_eq_pairwise`, `anisotropic_moment_x_eq_force`, `anisotropic_virial_identity`, `not_exists_isAnisotropicCC_of_nonpos` | `PleiadLimits.lean`, `AnisotropicCC.lean` |
| §5.1–5.3 Conc. 13 (``), Lem. 14 (``), Thm. 15 (``), App. A.2–A.3 Lem. 20 (``) | `card_isAnisotropicCC_of_neg_pos`, `card_isAnisotropicCC_of_pos_neg`, `anisotropicEquivRealProdPermZeroPos`, `dist_ge_of_isAnisotropicCC`, `abs_x_sub_lt_of_isAnisotropicCC`, `abs_x_le_of_isAnisotropicCC`, `abs_x_le_four_of_isAnisotropicCC` | `AnisotropicBounds.lean` |
| §6.1–6.3 Thm. 16 (``), $k = 2$, Thm. 17 (``), App. A.4–A.5 | `collinearDiffMatrix_mulVec_consecDiff_x`, `axis_parallel_of_isAnisotropicCC_collinear`, `coord_eq_zero_of_isAnisotropicCC_collinear`, `card_collinear_isAnisotropicCC`, `card_isAnisotropicCC_fin_two`, `isoscelesTriangle_main`, `eq_isoscelesTriangle_of_isAnisotropicCC`, `fourIsoscelesTriangles_theorem` | `AnalyticalCollinearTriangle.lean` |
| §6.4 Thms. 18–19 (``, ``), App. A.6–A.7 | `existsUnique_rhombusRatio`, `existsUnique_rhombusSide`, `existsUnique_rhombus_isAnisotropicCC`, `exists_rhombus_isAnisotropicCC`, `existsUnique_rectangleAngle`, `existsUnique_rectangleRadius`, `existsUnique_rectangle_isAnisotropicCC`, `exists_rectangle_isAnisotropicCC` | `AnalyticalQuadrilaterals.lean` |
| App. A.8 Lems. 21–22 (``, ``) & §7.3–7.4 $(2 + k)$-body continuation | `twoPrimaryPotential`, `l4HessianMatrix`, `posDef_l4HessianMatrix`, `charpoly_l4HessianMatrix`, `hasEigenvalue_restrictedHessian_lagrangePointL4Centered_iff`, `l4Eigenvalue_diff_ge`, `l4Eigenvalue_diff_lt`, `l4EigenvalueMin_sub_linear_isBigO`, `l4EigenvalueMin_equalMass`, `l4EigenvalueMax_equalMass`, `exists_twoPlusTwo_l4_continuation_isNonDegenerateCC` | `LagrangePointL4.lean` |

## Supporting Library Modules

- `PaperLib/Dynamics/NBody/Moulton.lean`: F. R. Moulton's 1910 theorem on collinear central
  configurations for arbitrary $N \ge 2$ and positive masses (permutation invariance, canonical
  sorting of collision-free tuples, positive-definite collinear second-variation quadratic form,
  uniqueness and scaling on the strictly increasing cone, explicit $N!$ bijections with
  `Equiv.Perm (Fin N)`, and closed-form $N = 2, 3$ equal-mass configurations).
