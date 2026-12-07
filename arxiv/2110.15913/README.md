# The Jacobi Operator and its Donoghue $m$-Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
`arXiv:2110.15913v1`, exported under `Papers.arxiv_2110_15913` in
`namespace Papers.arxiv_2110_15913`.

## Formalization Notes

### Source Statement Notes and Formalization notes (`arXiv:2110.15913v1`)

This document records two minor statement discrepancies encountered while formalizing
`arXiv:2110.15913v1` (Fritz Gesztesy, Mateusz Piorkowski, and Jonathan Stanfill, *"The Jacobi
operator and its Donoghue $m$-functions"*, https://arxiv.org/abs/2110.15913). Both items are
typographical / normalization discrepancies whose amended forms hold under the paper's standing
hypotheses, and all downstream results in the paper are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Missing Projection Normalization $[\mathrm{Im}(m_0(i))]^{-1} = \|\psi(i)\|_{L^2}^{-2}$ in Theorem 4.2 and Subsection 5.2

- **Source location**:
  - Theorem 4.2 (`\lb{t3.2}`, `main.tex:997–999`, `arXiv:2110.15913v1`)
  - Subsection 5.2 Equation `(5.19)` (`main.tex:1266–1268`, `arXiv:2110.15913v1`)
- **Printed formula**:
  For $\gamma \in (0, \pi)$ and $z \in \mathbb{C} \setminus \mathbb{R}$, Theorem 4.2 writes
  $$M_{T_\gamma, \mathcal{N}_i}^{Do}(z) = M_{T_0, \mathcal{N}_i}^{Do}(z) + (i - z)\,\frac{\widetilde{\psi}'(z, a) - \widetilde{\psi}'(-i, a)}{\cot(\gamma) + \widetilde{\psi}'(z, a)}\,(\psi(\overline{z}, \cdot), \cdot)_{L^2((a, b); r\,dx)}\,\psi(i, \cdot)\big|_{\mathcal{N}_i},$$
  and Subsection 5.2 `(5.19)` repeats the same formula for $T_{\gamma, \alpha, \beta}$ with $m_{0,\alpha,\beta}(z) = \widetilde{\psi}'_{0,\alpha,\beta}(z, -1)$.
- **Mathematical note**:
  The Weyl–Titchmarsh solution $\psi(z, \cdot)$ is normalized at the boundary by $\widetilde{\psi}(z, a) = 1$ (`main.tex:962`), so by Green's formula its $L^2((a, b); r\,dx)$ norm at $z = i$ satisfies
  $$\|\psi(i, \cdot)\|_{L^2((a, b); r\,dx)}^2 = \mathrm{Im}(\widetilde{\psi}'(i, a)) = \mathrm{Im}(m_0(i)) > 0$$
  rather than $\|\psi(i, \cdot)\|_{L^2}^2 = 1$ in general. Consequently, the orthogonal projection $P_{\mathcal{N}_i}$ onto the one-dimensional deficiency subspace $\mathcal{N}_i = \mathrm{span}\{\psi(i, \cdot)\}$ in $M_{T_\gamma, \mathcal{N}_i}^{Do}(z) = z I_{\mathcal{N}_i} + (z^2 + 1) P_{\mathcal{N}_i}(T_\gamma - z I)^{-1} P_{\mathcal{N}_i}\big|_{\mathcal{N}_i}$ contributes a factor $\|\psi(i, \cdot)\|_{L^2}^{-2} = [\mathrm{Im}(m_0(i))]^{-1}$ to the rank-one perturbation term:
  $$M_{T_\gamma, \mathcal{N}_i}^{Do}(z) = M_{T_0, \mathcal{N}_i}^{Do}(z) + \frac{(i - z)\,(m_0(z) - m_0(-i))}{\mathrm{Im}(m_0(i))\,(\cot(\gamma) + m_0(z))}\,(\psi(\overline{z}, \cdot), \cdot)_{L^2((a, b); r\,dx)}\,\psi(i, \cdot)\big|_{\mathcal{N}_i}.$$
  Notice that the Dirichlet term $M_{T_0, \mathcal{N}_i}^{Do}(z) = [-i + (m_0(z) - m_0(-i)) / \mathrm{Im}(m_0(i))]\,I_{\mathcal{N}_i}$ on the line immediately preceding (`main.tex:996` and `main.tex:1265`) already retains this $[\mathrm{Im}(m_0(i))]^{-1}$ factor, and with the restored factor $M_{T_\gamma, \mathcal{N}_i}^{Do}(i) = i I_{\mathcal{N}_i}$ and $M_{T_\gamma, \mathcal{N}_i}^{Do}(-i) = -i I_{\mathcal{N}_i}$ hold identically for all $\gamma \in (0, \pi)$ (whereas without $[\mathrm{Im}(m_0(i))]^{-1}$, evaluating at $z = -1 + i$ fails whenever $\mathrm{Im}(m_0(i)) \neq 1$).
- **Lean disproof, non-vacuity, and amended theorems**:
  - Exact discrepancy characterization: `Papers.arxiv_2110_15913.donoghueMDeficiency_slOneLCExt_eq_unnormalized_iff` (`DonoghueOneLC.lean`) and `Papers.arxiv_2110_15913.donoghueM_jacobiOneLC_eq_unnormalized_forall_iff` (`JacobiDonoghueOneLC.lean`).
  - Concrete Jacobi counterexample & disproof on canonical Hypothesis 4.1 / Subsection 5.2 carriers ($\alpha = 10 \in [1, \infty)$, $\beta = 0 \in (-1, 1)$, $z = -1 + i$): `Papers.arxiv_2110_15913.jacobiWeylM_ten_zero_I_im_lt_one` and `Papers.arxiv_2110_15913.jacobiOneLC_donoghueM_ne_unnormalized` (`JacobiDonoghueOneLC.lean`), together with general frame-rescaling counterexamples `Papers.arxiv_2110_15913.exists_rescaled_frame_donoghueMDeficiency_ne_unnormalized` (`DonoghueOneLC.lean`).
  - Non-vacuity of standing hypotheses: `Papers.arxiv_2110_15913.jacobiHyp2_1`, `Papers.arxiv_2110_15913.isLimitCircleAtLeft_jacobi_iff`, `Papers.arxiv_2110_15913.isLimitPointAtRight_jacobi_iff`, and `Papers.arxiv_2110_15913.isRealSLLeftBoundaryFrame_jacobiOneLCFrame`.
  - Amended theorems: `Papers.arxiv_2110_15913.donoghueMDeficiency_slOneLCExt_repaired`, `Papers.arxiv_2110_15913.donoghueMDeficiency_slOneLCExt_eq_smul_id` (`DonoghueOneLC.lean`), and `Papers.arxiv_2110_15913.donoghueM_jacobiOneLC_extensions` (`JacobiDonoghueOneLC.lean`).

---

### 2. Endpoint Sign at $x \downarrow -1$ and $\alpha = 1$ / $\beta = 1$ Logarithmic Remainder in Equation `(5.4)`

- **Source location**: Equation `(5.4)` (`\lb{6.5}`, `main.tex:1040–1041`, `arXiv:2110.15913v1`).
- **Printed formula**:
  For $y_{2,\alpha,\beta}(x) = \int_0^x (1 - x')^{-1 - \alpha}(1 + x')^{-1 - \beta}\,dx'$ (`main.tex:1038`), Equation `(5.4)` states as $x \uparrow 1$ (resp., $x \downarrow -1$):
  $$y_{2,\alpha,\beta}(x) = \begin{cases} -2^{-1 - \beta}\,\ln(1 - x) + O(1) \quad (\text{resp., } -2^{-1 - \alpha}\,\ln(1 + x) + O(1)), & \alpha = 0 \text{ (resp., } \beta = 0\text{)}, \\ 2^{-1 - \beta}\,\alpha^{-1}\,(1 - x)^{-\alpha}[1 + O(1 - x)] + O(1) \quad (\text{resp., } 2^{-1 - \alpha}\,\beta^{-1}\,(1 + x)^{-\beta}[1 + O(1 + x)] + O(1)), & \alpha \neq 0 \text{ (resp., } \beta \neq 0\text{)}. \end{cases}$$
- **Mathematical note**:
  1. **Sign as $x \downarrow -1$**: Because $(1 - x')^{-1 - \alpha}(1 + x')^{-1 - \beta} > 0$ on $(-1, 1)$ and the lower limit of integration is $0$, for $x \in (-1, 0)$ one has $y_{2,\alpha,\beta}(x) = -\int_x^0 (1 - x')^{-1 - \alpha}(1 + x')^{-1 - \beta}\,dx' < 0$. Hence as $x \downarrow -1$, the leading term carries the opposite sign: $+2^{-1 - \alpha}\ln(1 + x) + O(1)$ when $\beta = 0$, and $-2^{-1 - \alpha}\beta^{-1}(1 + x)^{-\beta}[1 + O(1 + x)] + O(1)$ when $\beta \neq 0, 1$ (matching the principal/nonprincipal asymptotics in `(5.8)` at `main.tex:1074–1087`).
  2. **Logarithmic second-order term at $\alpha = 1$ (resp., $\beta = 1$)**: When $\alpha = 1$ as $x \uparrow 1$, expanding $(1 + x')^{-1 - \beta} = 2^{-1 - \beta}[1 + \frac{1 + \beta}{2}(1 - x') + O((1 - x')^2)]$ against $(1 - x')^{-2}$ integrates the linear term $(1 - x')^{-1}$ to a logarithmic term $-\frac{1 + \beta}{2}\,2^{-1 - \beta}\ln(1 - x)$, which is $O(|\ln(1 - x)|)$ whenever $\beta \neq -1$ rather than absorbed into $(1 - x)^{-1}\cdot O(1 - x) + O(1) = O(1)$ (for instance, at $\alpha = 1, \beta = 0$, $y_{2,1,0}(x) = \frac{1}{2}((1 - x)^{-1} - 1) - \frac{1}{4}\ln(1 - x) + \frac{1}{4}\ln(1 + x)$), while the logarithmic term vanishes when $\beta = -1$. The symmetric statement holds at $\beta = 1$ as $x \downarrow -1$ (where the logarithmic term vanishes when $\alpha = -1$).
- **Lean disproof, non-vacuity, and amended theorems**:
  - Disproof of the printed $x \downarrow -1$ sign and of the $O(1)$ remainder at $\alpha = 1, \beta = 0$: `Papers.arxiv_2110_15913.jacobiZeroSol2_pos_and_neg` (`JacobiClassification.lean`), `Papers.arxiv_2110_15913.jacobiZeroSol2_left_sign_disproof`, and `Papers.arxiv_2110_15913.jacobiZeroSol2_alpha_one_remainder_disproof` (`JacobiDonoghueOneLC.lean`).
  - Non-vacuity of standing hypotheses ($\alpha, \beta \in \mathbb{R}$ in `(5.2)`): `Papers.arxiv_2110_15913.jacobiHyp2_1`.
  - Repaired asymptotic theorems across all $\alpha, \beta \in \mathbb{R}$ (and all downstream limit-circle/limit-point classifications `(5.5)`): `Papers.arxiv_2110_15913.jacobiZeroSol2_asymptotics_right`, `Papers.arxiv_2110_15913.jacobiZeroSol2_asymptotics_left`, `Papers.arxiv_2110_15913.isRegularAtLeft_jacobi_iff`, `Papers.arxiv_2110_15913.isRegularAtRight_jacobi_iff`, `Papers.arxiv_2110_15913.isLimitCircleAtLeft_jacobi_iff`, and `Papers.arxiv_2110_15913.isLimitCircleAtRight_jacobi_iff` (`JacobiClassification.lean`).

## Source & Attribution

- **Title**: *The Jacobi operator and its Donoghue $m$-functions*
- **Author(s)**: Fritz Gesztesy, Mateusz Piorkowski, Jonathan Stanfill
- **Copyright**: Copyright © 2021 Fritz Gesztesy, Mateusz Piorkowski, Jonathan Stanfill (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.15913 (`arXiv:2110.15913v1`); DOI: https://doi.org/10.1007/978-3-031-38020-4_7; Oper. Theory: Adv. Appl., Vol. 292, Birkhäuser, Springer, Cham (2023), pp. 145–181
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled sections (`Sections 1–5` and `Appendices A–C` of `arXiv:2110.15913v1`) are formalized
in `namespace Papers.arxiv_2110_15913` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no additional axioms or conditional conjecture hypotheses. Two minor
typographical statement discrepancies in the source preprint (the missing
`[\mathrm{Im}(m_0(i))]^{-1} = \|\psi(i)\|_{L^2}^{-2}` normalization factor on the rank-one
perturbation term in Theorem 4.2 and Subsection 5.2 `(5.19)`, and the `x \downarrow -1` leading sign and
`\alpha = 1` / `\beta = 1` logarithmic remainder in `(5.4)`) are accompanied by public
counterexample/disproof theorems and proved in amended form; see `## Formalization Notes`.

## Source-to-Lean Module Map

| Paper section (`main.tex`, `arXiv:2110.15913v1`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| **Section 1**: Introduction — abstract Donoghue $m$-operators `(1.1)`–`(1.8)` (`lines 386–474`) | `AbstractDonoghue.lean` | `donoghueM`, `donoghueMDeficiency`, `donoghueM_apply_eq_proj_z_smul_add`, `donoghueM_I`, `donoghueM_neg_I`, `adjoint_donoghueM`, `analyticOnNhd_donoghueM`, `im_donoghueM_div_im_ge`, `donoghueDiagMeasure`, `inner_donoghueM_eq_integral`, `integral_inv_one_add_sq_donoghueDiagMeasure`, `donoghueDiagMeasure_univ_eq_top` |
| **Section 2**: Three-coefficient Sturm–Liouville background, Hypothesis 2.1, `T_min` & `T_max` (`lines 478–530`) | `SturmLiouvilleQuasi.lean`, `SturmLiouville.lean`, `SturmLiouvilleOp.lean`, `SturmLiouvilleAdjoint.lean` | `Hypothesis2_1`, `IsQuasiDiffPair`, `IsSLQuasiSol`, `slHomSol`, `variation_of_parameters`, `slMaxOp`, `slPreminOp`, `slMinOp`, `slMaxOp_green_formula`, `adjoint_slPreminOp`, `adjoint_slMinOp`, `adjoint_slMaxOp` |
| **Section 2**: Weyl's Alternative (Theorem 2.2), Definition 2.3, Deficiency Indices (Theorem 2.4) (`lines 531–581`) | `WeylAlternative.lean`, `WeylLimitCircle.lean`, `DeficiencyIndices.lean` | `IsLimitCircleAtLeft`, `IsLimitPointAtLeft`, `IsLimitCircleAtRight`, `IsLimitPointAtRight`, `IsQuasiRegular`, `weyl_alternative_right`, `weyl_alternative_left`, `hasDeficiencyIndices_slMinOp`, `isSelfAdjoint_slMinOp_iff`, `slMinOp_eq_slMaxOp_iff_limitPoint` |
| **Section 2**: Self-adjoint extensions (Theorem 2.5) (`lines 585–636`) | `BoundaryValues.lean`, `SelfAdjointExtensions.lean` | `IsSLBoundaryFrame`, `IsRealSLBoundaryFrame`, `IsSLLeftBoundaryFrame`, `bcVal1Left`, `bcVal2Left`, `bcVal1Right`, `bcVal2Right`, `slSepExt`, `slCoupledExt`, `slOneLCExt`, `isSelfAdjoint_slSepExt`, `isSelfAdjoint_slCoupledExt`, `eq_slSepExt_or_slCoupledExt_of_isSelfAdjoint`, `isSelfAdjoint_slOneLCExt`, `existsUnique_slOneLCExt_of_isSelfAdjoint` |
| **Section 2**: Nonoscillation, Theorem 2.7, principal solutions (Definition 2.8), Friedrichs extensions (Theorems 2.9 & 2.10) (`lines 639–750`) | `OscillationTheory.lean`, `SemiboundedTFAE.lean`, `PrincipalSolutions.lean`, `FriedrichsBoundary.lean`, `FriedrichsExtension.lean` | `IsDisconjugateOn`, `IsNonoscillatoryNearRight`, `semibounded_slMinOp_tfae`, `IsPrincipalNonprincipalPairLeft`, `IsPrincipalNonprincipalPairRight`, `exists_principalNonprincipalPairLeft`, `tendsto_bcValLeft_quotients`, `slMinOp_friedrichsExtension_eq_slSepExt_zero`, `slMinOp_friedrichsExtension_eq_slOneLCExt_zero` |
| **Section 3**: Two-limit-circle Donoghue $m$-functions (Hypothesis 3.1, Theorem 3.2, Remark 3.3 `(3.30)`) (`lines 754–949`) | `DonoghueTwoLCBasis.lean`, `DonoghueTwoLC.lean` | `slTwoLCU1`, `slTwoLCU2`, `slTwoLCGramMat`, `slTwoLCBasisPlus`, `donoghueMDeficiency_slSepExt_zero`, `donoghueMDeficiency_slSepExt_right_zero`, `donoghueMDeficiency_slSepExt_left_zero`, `slTwoLCKSepMat`, `donoghueMDeficiency_slSepExt`, `slTwoLCKCoupledMat`, `donoghueMDeficiency_slCoupledExt_of_ne_zero`, `donoghueMDeficiency_slCoupledExt_of_eq_zero`, `kreinExtension_slCoupledExt_and_KMat` |
| **Section 4**: One-limit-circle Donoghue $m$-functions (Hypothesis 4.1, Theorem 4.2) (`lines 953–1002`) | `DonoghueOneLC.lean` | `slOneLCWeylSol`, `slOneLCWeylM`, `donoghueMDeficiency_slOneLCExt_zero`, `donoghueMDeficiency_slOneLCExt_repaired`, `donoghueMDeficiency_slOneLCExt_eq_smul_id`, `donoghueMDeficiency_slOneLCExt_eq_unnormalized_iff`, `exists_rescaled_frame_donoghueMDeficiency_ne_unnormalized` |
| **Section 5 (opening)**: Jacobi operator `\tau_{\alpha,\beta}`, `(5.4)`–`(5.13)`, Remark 5.1, minimal domain & Friedrichs extensions (`lines 1007–1180`) | `JacobiCoeffs.lean`, `JacobiClassification.lean`, `JacobiBoundary.lean`, `JacobiFriedrichsSpectrum.lean` | `jacobiP`, `jacobiR`, `jacobiHyp2_1`, `jacobiMinOp`, `jacobiMaxOp`, `jacobiZeroSol2_asymptotics_right`, `jacobiZeroSol2_asymptotics_left`, `isRegularAtLeft_jacobi_iff`, `isLimitCircleAtLeft_jacobi_iff`, `remark5_1_specializations`, `exists_jacobiPrincipalPairLeft`, `bcValLeft_jacobiTwoLCFrame_limits_and_wronskTilde`, `jacobiMinOp_friedrichsExtension_eq_slSepExt_zero`, `jacobiMinOp_friedrichsExtension_eq_slOneLCExt_zero` |
| **Subsection 5.1**: Two-limit-circle Jacobi Donoghue $m$-functions `(5.15)` & Krein–von Neumann matrices `(5.17)` (`lines 1185–1243`) | `JacobiDonoghueTwoLC.lean`, `JacobiFriedrichsSpectrum.lean` | `jacobiU1`, `jacobiU2`, `slTwoLCU1_U2_and_primes_jacobi`, `donoghueM_jacobiTwoLC_extensions`, `IsStrictlyPositiveJacobiTwoLC`, `jacobiKreinMat`, `jacobiKreinSL`, `kreinExtension_jacobiTwoLC`, `jacobiTwoLC_nonneg_not_strictlyPositive` |
| **Subsection 5.2**: One-limit-point Jacobi Weyl & Donoghue $m$-functions `(I)`–`(VI)` (`(5.20)`–`(5.26)`) & reflection (`lines 1247–1353`) | `JacobiWeylOneLC.lean`, `JacobiDonoghueOneLC.lean`, `JacobiFriedrichsSpectrum.lean` | `jacobiWeylM`, `jacobiPsi0`, `jacobiWeylM_six_cases`, `jacobiPsi0_piecewise`, `slOneLCWeylM_and_Sol_jacobi`, `jacobiOneLC_friedrichs_spectra`, `donoghueM_jacobiOneLC_extensions`, `donoghueM_jacobiOneLC_eq_unnormalized_forall_iff`, `jacobiOneLC_donoghueM_ne_unnormalized`, `jacobiReflectLIE`, `jacobiReflectLIE_intertwines_maxOp_and_minOp` |
| **Appendix A**: Hypergeometric & Jacobi Frobenius equations, symmetries, Remark A.1 & Table 1 (`lines 1362–1580`) | `HypergeometricConnection.lean`, `JacobiSolutions.lean`, `JacobiSymmetries.lean` | `hypergeomDiffOp`, `jacobiDiffExpr`, `hgW10`, `hgW20`, `hgW20Ln`, `jacobiY1Neg`, `jacobiY2ZeroNeg`, `jacobiY2Neg`, `jacobiY1Pos`, `jacobiY2ZeroPos`, `jacobiY2Pos`, `jacobiDiffExpr_conjugate_both`, `jacobiDiffExpr_table1_first`..`fourth` |
| **Appendix B**: Hypergeometric connection formulas (`lines 1585–1663`) | `AppendixBConnection.lean` | `hgW10_connection`, `hgW20_connection`, `hgW11_connection`, `hgW21_connection`, `digammaPairDivGamma`, `hgW10_add_connection_entire`, `hgW10_add_connection_digamma`, `hgW20Ln_connection_entire`, `sin_mul_hgW21Ln_legendre_connection_entire` |
| **Appendix C**: Endpoint Wronskian limits `(C.1)`–`(C.4)` & Table 1 limits (`lines 1668–1753`) | `JacobiEndpointLimits.lean`, `JacobiRightConnections.lean`, `JacobiFrobeniusLogBounds.lean`, `JacobiRightLimits.lean`, `JacobiNormalizedSol.lean`, `JacobiTable1Limits.lean` | `jacobiWronskTildeNeg`, `jacobiWronskTildePrimeNeg`, `jacobiWronskTildePos`, `jacobiWronskTildePrimePos`, `jacobiPhi0`, `jacobiTheta0`, `jacobiWronskTildePos_jacobiY1Neg`, `jacobiWronskTildePrimePos_jacobiY1Neg`, `jacobiWronskTildePos_jacobiY2ZeroNeg`, `jacobiWronskTildePrimePos_jacobiY2ZeroNeg`, `jacobiWronskTildePos_jacobiY2Neg`, `jacobiWronskTildePrimePos_jacobiY2Neg`, `jacobiWronskTildeNeg_table1_first`..`fourth` |
