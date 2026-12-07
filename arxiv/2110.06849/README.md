# 2D Viscoelastic Equation from the Perspective of Lie Groups (`arXiv:2110.06849v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yadollah AryaNejad and Nishteman Zandi, *2D viscoelastic equation from the perspective of Lie groups* (`arXiv:2110.06849v2`, https://arxiv.org/abs/2110.06849), covering all compiled sections, tables, and proofs of `ViscoelasticEQ.tex` (Sections 1–4 and Tables 1–4, lines 1–498) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record twelve typographical and mathematical discrepancies identified in the compiled source `ViscoelasticEQ.tex` (`arXiv:2110.06849v2`, lines 1–498) of Yadollah AryaNejad and Nishteman Zandi, *2D viscoelastic equation from the perspective of Lie groups*, together with the corresponding Lean counterexamples and amended statements in `Papers.arxiv_2110_06849`.

### Section 2: Symmetry Algebra and Infinitesimal Generators

1. **Theorem 2.1 (`ViscoelasticEQ.tex`, lines 169–185)**:
   - *Source statement*: Prints $\xi^1 = c_1 y + c_2 y$, $\xi^2 = -c_1 y + c_3$, and
     $$\phi_2 = -a\partial_{xxt}F_2 + c_5 f - a\partial_{ttt}F_2 - b\partial_{xx}F_2 - b\partial_{yy}F_2 + \partial_{tt}F_2 - a\partial_{yyt}F_2 - \partial_{tt}F_2.$$
   - *Discrepancy*: The rotation coefficients should be $\xi^1 = c_1 y + c_2$ and $\xi^2 = -c_1 x + c_3$ (matching Corollary 2.2 on lines 210–213); in $\phi_2$, the terms $+\partial_{tt}F_2$ and $-\partial_{tt}F_2$ cancel while $-a\partial_{ttt}F_2$ is extraneous, whereas the true superposition condition is $\phi_2 = \partial_{tt}F_2 - a(\partial_{xxt}F_2 + \partial_{yyt}F_2) - b(\partial_{xx}F_2 + \partial_{yy}F_2)$. The 5-dimensional-plus-$X_{F_2}$ classification also relies tacitly on $a \neq 0$ and $b \neq 0$ (extra scaling generators `genScale0` and `genWaveScale` enter when $b = 0$ or $a = 0$).
   - *Formalization*: `Papers.arxiv_2110_06849.not_isPdePointSymmetryOn_printedSec2Generator` refutes the printed $c_1 = 1$ generator $y\partial_x - y\partial_y$ whenever $b \neq 0$; `Papers.arxiv_2110_06849.determining_system_excerpt` and `xi_classification_of_ne_zero` extract the determining system and integrate $(\xi^1, \xi^2, \xi^3)$ for $a \neq 0$; `isPdePointSymmetryOn_viscoelasticPde_of_a_ne_zero`, `isPdePointSymmetryOn_viscoelasticPde_iff`, `isPdePointSymmetryOn_viscoelasticPde_smooth_iff`, and `viscoelasticPde_symmetry_params_unique` prove the sharp necessary-and-sufficient classification and parameter uniqueness when $a \neq 0$ and $b \neq 0$; and `isPdePointSymmetryOn_genScale0_zero_b` / `not_isPdePointSymmetryOn_genScale0_of_ne_zero` / `not_mem_span_genScale0` and `isPdePointSymmetryOn_genWaveScale_zero_a` / `not_isPdePointSymmetryOn_genWaveScale_of_ne_zero` / `not_mem_span_genWaveScale` prove the exact sharpness of $a \neq 0$ and $b \neq 0$.

2. **Section 2 Corollary 2.2 (`ViscoelasticEQ.tex`, lines 205–218)**:
   - *Source statement*: Lists $X_\alpha = \alpha \partial_u$ without stating the condition on $\alpha$ (line 184 mentions "$\alpha(u)$ is a function satisfying Eq. (1)").
   - *Discrepancy*: For $X_\alpha = \alpha(x, y, t)\,\partial_u$ to be a point symmetry of Eq. (1), $\alpha$ must depend only on $(x, y, t)$ and satisfy the *homogeneous* 2D viscoelastic equation $\alpha_{tt} - a(\alpha_{xxt} + \alpha_{yyt}) - b(\alpha_{xx} + \alpha_{yy}) = 0$, corresponding to symmetries in the Theorem 2.1 family that preserve $f = 0$.
   - *Formalization*: `Papers.arxiv_2110_06849.isPdePointSymmetryOn_genXAlpha_iff` proves the sharp equivalence for $X_\alpha$, `Papers.arxiv_2110_06849.isPdePointSymmetryOn_viscoelasticPde_homogeneous_iff` proves the complete Corollary 2.2 equivalence under `IsHomogeneousPreserving`, and `not_isPdePointSymmetryOn_genXAlpha_t_sq` together with `genF2_t_sq_isSymmetry_not_homogeneous` refute $\alpha(x, y, t) = t^2$ as a pure-$\partial_u$ symmetry while exhibiting `genF2 a b (fun p ↦ p 2 ^ 2)` as an inhomogeneous symmetry that fails to preserve $f = 0$.

### Section 3: Adjoint Representation and Optimal One-Dimensional System

3. **Section 3 Table 2 (`ViscoelasticEQ.tex`, lines 268–290)**:
   - *Source statement*: Row $X_1$ prints $\mathrm{Ad}(\exp(s X_1))X_2 = X_2 - s X_4$ and $\mathrm{Ad}(\exp(s X_1))X_4 = X_4$; row $X_2$ prints $\mathrm{Ad}(\exp(s X_2))X_1 = X_1 + s X_4$ and $\mathrm{Ad}(\exp(s X_2))X_4 = X_4$.
   - *Discrepancy*: From Table 1 ($[X_1, X_2] = 0$, $[X_1, X_4] = -X_2$, $[X_2, X_4] = X_1$) and $\mathrm{Ad}(\exp(s X_t))X_r = X_r - s[X_t, X_r] + \cdots$, the translations $X_1, X_2$ commute while $\mathrm{Ad}(\exp(s X_1))X_4 = X_4 + s X_2$ and $\mathrm{Ad}(\exp(s X_2))X_4 = X_4 - s X_1$.
   - *Formalization*: Refuted by `adFlowX1_algX2_ne_printed`, `adFlowX1_algX4_ne_printed`, `adFlowX2_algX1_ne_printed`, and `adFlowX2_algX4_ne_printed`; exact actions proved in `adFlowX1_algX2`, `adFlowX1_algX4`, `adFlowX2_algX1`, and `adFlowX2_algX4`.

4. **Section 3 Proof Matrices $M_1^s, M_2^s$ (`ViscoelasticEQ.tex`, lines 304–321)**:
   - *Source statement*: Prints $M_1^s$ with $-s_1$ in entry $(1, 3)$ (0-indexed) and $M_2^s$ with $+s_2$ in entry $(0, 3)$.
   - *Discrepancy*: Relative to the column-vector basis matrix `toMatrix` (which has $+s$ in $(1, 3)$ for $M_1^s$ and $-s$ in $(0, 3)$ for $M_2^s$), both off-diagonal entries have the opposite sign; they also differ from the row-vector transpose `(toMatrix _)ᵀ` (whereas $M_4^s = (\mathrm{toMatrix}(\mathrm{adFlowX4}\,s))^{\mathsf{T}}$).
   - *Formalization*: `toMatrix_adFlowX1_ne_printedMat1`, `toMatrix_adFlowX1_transpose_ne_printedMat1`, `toMatrix_adFlowX2_ne_printedMat2`, `toMatrix_adFlowX2_transpose_ne_printedMat2`, and `toMatrix_adFlowX4_eq_transpose_printedMat4`.

5. **Section 3 Proof Elimination Parameters (`ViscoelasticEQ.tex`, lines 350–352)**:
   - *Source statement*: For $a_4 \neq 0$, sets $s_2 = -(a_4 / a_1)$ and $s_1 = a_4 / a_2$ to eliminate the coefficients of $X_1$ and $X_2$.
   - *Discrepancy*: Those expressions divide by $a_1$ or $a_2$ (which may be zero when $a_4 \neq 0$) and invert the required ratio; the unique parameters clearing the $X_1$ and $X_2$ components of $\sum_{i=1}^5 a_i X_i$ are $s_2 = a_1 / a_4$ and $s_1 = -a_2 / a_4$.
   - *Formalization*: `adFlowX2_printedParam_zero_counterexample`, `adFlowX1_adFlowX2_printedParam_nonzero_counterexample`, and `repr_adFlowX1_adFlowX2_eq_zero_iff`.

6. **Section 3 Theorem 3.1 Printed List (`ViscoelasticEQ.tex`, lines 255–267)**:
   - *Source statement*: Lists (1) $X_1 + c_1 X_3 + c_2 X_5$, (2) $X_3 + c_1 X_3 + c_2 X_5$, (3) $X_4 + c_1 X_3 + c_2 X_5$, (4) $X_3 + c_1 X_5$.
   - *Discrepancy*: Branch (2) has a typo $X_3$ for $X_2$, so $c_1 = -1, c_2 = 0$ produces the zero vector, branch (2) overlaps branch (4), collinear vectors such as $X_5$ and $2 X_5$ appear in the same branch, and branch (4) omits $X_5$.
   - *Formalization*: `zero_mem_printedOptimalVectors`, `printedOptimalVectors_branch2_overlap_branch4`, and `not_exists_conjugate_branch4_algX5`.

7. **Section 3 Optimal System Redundancies and Missing $X_5$ Branch (`ViscoelasticEQ.tex`, lines 255–267 & 353–359)**:
   - *Source statement*: Even after replacing branch (2)'s leading $X_3$ by $X_2$, the proof leaves $c_1, c_2 \in \mathbb{R}$ unrestricted in $X_2 + c_1 X_3 + c_2 X_5$ and omits the standalone central generator $X_5$.
   - *Discrepancy*: Under $\mathrm{Ad}(\exp(\frac{\pi}{2} X_4))$, $X_2$ maps to $X_1$, and under $\mathrm{Ad}(\exp(\pi X_4))$, $X_1 + c_1 X_3 + c_2 X_5$ maps to $-(X_1 - c_1 X_3 - c_2 X_5)$, so unrestricted $(c_1, c_2)$ duplicates representatives while $X_5$ is unreachable from $X_3 + c_1 X_5$.
   - *Formalization*: `adFlowX4_pi_div_two_algX2`, `adFlowX4_pi_algX1_add_algX3`, `not_exists_conjugate_intendedOptimalVectors_algX5`, and the repaired optimal systems `isOptimalOneDimSystem_repairedOptimalVectors` and `isOptimalSubalgebraSystem_repairedOptimalSubalgebras`.

### Section 4: Similarity Variables and Reduced PDEs

8. **Section 4 Table 4 Rows 1 and 2 (`ViscoelasticEQ.tex`, lines 393–394)**:
   - *Source statement*: Prints $h_{\eta\eta} - a h_{\xi\xi\eta} - a h_{\eta\eta\eta} - b h_{\xi\xi} - b h_{\eta\eta} - g = 0$ for both $H_1 = X_1$ ($\xi = y, \eta = t$) and $H_2 = X_2$ ($\xi = x, \eta = t$).
   - *Discrepancy*: Because $u$ is independent of $x$ (for $H_1$) or $y$ (for $H_2$), the spatial Laplacian $\Delta u$ reduces to $h_{\xi\xi}$ rather than $h_{\xi\xi} + h_{\eta\eta}$; the terms $-a h_{\eta\eta\eta} - b h_{\eta\eta}$ are extraneous. The exact reduced PDE is $h_{\eta\eta} - a h_{\xi\xi\eta} - b h_{\xi\xi} - g = 0$.
   - *Formalization*: `printedReducedResidual1_counterexample`, `printedReducedResidual2_counterexample`, `isViscoelasticSolution_comp_simMap1_iff`, and `isViscoelasticSolution_comp_simMap2_iff`.

9. **Section 4 Table 4 Row 3 (`ViscoelasticEQ.tex`, line 395)**:
   - *Source statement*: Prints $h_{\eta\eta} - a h_{\xi\xi\eta} - a h_{\eta\eta\eta} - b h_{\xi\xi} - b h_{\eta\eta} - g = 0$ for $H_3 = X_3 = \partial_t$ ($\xi = x, \eta = y$).
   - *Discrepancy*: For stationary solutions $u(x, y, t) = h(x, y)$, all $t$-derivatives vanish, so Eq. (1) reduces to $-b(h_{\xi\xi} + h_{\eta\eta}) - g = 0$.
   - *Formalization*: `printedReducedResidual3_counterexample` (holding unconditionally for all $a, b \in \mathbb{R}$) and `isViscoelasticSolution_comp_simMap3_iff`.

10. **Section 4 Table 4 Row 4 (`ViscoelasticEQ.tex`, line 396)**:
    - *Source statement*: Prints $h_{\xi\xi} + a h_{\xi\xi\eta} + a h_{\eta\eta\xi} + a h_{\xi\xi\xi} - b h_{\xi\xi} - b h_{\eta\eta} - b h_{\xi\xi} - g = 0$ for $H_4 = X_1 + X_3$ ($\xi = x - t, \eta = y$).
    - *Discrepancy*: Since $\partial_t = -\partial_\xi$ and $\partial_x = \partial_\xi$, the mixed derivative $-a u_{xxt}$ equals $+a h_{\xi\xi\xi}$ (not $+a h_{\xi\xi\eta}$), and $-b u_{xx}$ contributes $-b h_{\xi\xi}$ once (not twice). The exact reduced PDE is $(1 - b)h_{\xi\xi} + a h_{\xi\xi\xi} + a h_{\xi\eta\eta} - b h_{\eta\eta} - g = 0$.
    - *Formalization*: `printedReducedResidual4_counterexample` and `isViscoelasticSolution_comp_simMap4_iff`.

11. **Section 4 Table 4 Row 5 and Eq. (12) (`ViscoelasticEQ.tex`, lines 397 & 435)**:
    - *Source statement*: Prints $h_{\eta\eta} + a h_{\xi\xi\eta} + a h_{\eta\eta\eta} + a h_{\eta\eta\eta} - b h_{\xi\xi} - b h_{\xi\xi} - b h_{\eta\eta} - b h_{\eta\eta} - g = 0$ for $\xi = x, \eta = y - t$.
    - *Discrepancy*: The terms $a h_{\eta\eta\eta}$, $-b h_{\xi\xi}$, and $-b h_{\eta\eta}$ are each duplicated; the exact reduced PDE is $(1 - b)h_{\eta\eta} + a h_{\xi\xi\eta} + a h_{\eta\eta\eta} - b h_{\xi\xi} - g = 0$.
    - *Formalization*: `printedReducedResidual5_counterexample` and `isViscoelasticSolution_comp_simMap5_iff`.

12. **Section 4 Generator Label for Case (5) (`ViscoelasticEQ.tex`, lines 419 & 437)**:
    - *Source statement*: Writes $H_5 := X_1 + X_3$ on line 419 and refers to "Subalgebra $X_1 + X_3$" on line 437 while integrating $dx/0 = dy/1 = dt/1 = du/0$ (line 422) to obtain $\xi = x, \eta = y - t$ (line 426).
    - *Discrepancy*: The characteristic system $dx/0 = dy/1 = dt/1$ and invariants $(x, y - t)$ belong to $H_5 = X_2 + X_3$ (Table 3 Row 5, line 374), whereas $X_1 + X_3$ is $H_4$ and does not annihilate $\xi = x$.
    - *Formalization*: `genH4_actionBase_simMap5_fst_ne_zero` and `isInvariantH5_iff`.

## Source & Attribution

- **Title**: *2D viscoelastic equation from the perspective of Lie groups*
- **Author(s)**: Yadollah AryaNejad, Nishteman Zandi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2110.06849 (`arXiv:2110.06849`, version `arXiv:2110.06849v2`); arXiv math.DG (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source coverage**: Formalizes every mathematical statement, table, and proof in `ViscoelasticEQ.tex` (`arXiv:2110.06849v2`, lines 1–498 up to `\end{document}`), including the 2D viscoelastic PDE, its 3rd-order jet prolongation, the determining equations and full necessary-and-sufficient classification of $C^3$ and $C^\infty$ point symmetries (under the implicit non-degeneracy hypothesis $a \neq 0, b \neq 0$, shown sharp by `genScale0` at $b = 0$ and `genWaveScale` at $a = 0$), parameter uniqueness, the homogeneous Corollary 2.2 characterization, the 5-dimensional symmetry Lie algebra and Table 1 brackets, the rotational flow $\Phi_\varepsilon$ of $X_4$, the adjoint representation (Table 2) and optimal 1D subalgebra system (Section 3), and the similarity invariants (Table 3) and reduced PDEs (Table 4, Section 4). Twelve typographical or mathematical discrepancies in the preprint are shown not to hold as stated by Lean counterexamples and repaired; see `## Formalization Notes`.

## Module Overview

| Module | Source Correspondence (`ViscoelasticEQ.tex`, `arXiv:2110.06849v2`) | Main Contents |
|:--- |:--- |:--- |
| [`Foundations.lean`](Papers/arxiv_2110_06849/Foundations.lean) | Section 1 (Eq. (1)), Section 2 (generators, Table 1, flow $\Phi_\varepsilon$) | 3rd-order jet formulation `viscoelasticPde`, coordinate residual `viscoelasticResidual`, point symmetry generators `genX1`–`genX5`, `genXAlpha`, `genF2`, sufficiency `isPdePointSymmetryOn_linearComb`, `isPdePointSymmetryOn_genXAlpha_iff`, Table 1 Lie brackets `lieBracket_table_genX`, and rotational flow invariance `viscoelasticResidual_comp_flowX4`. |
| [`JetProbes.lean`](Papers/arxiv_2110_06849/JetProbes.lean) | Section 2 (lines 148–167, on-shell 3-jet probes) | On-shell 3-jet family `onShellJet`, unit perturbations `unitJet`, probe identities `probe_order3_diff` and `probe_totalDeriv_of_order3`, base-only total derivative rules, and 1D integration helpers. |
| [`DeterminingEquations.lean`](Papers/arxiv_2110_06849/DeterminingEquations.lean) | Section 2 (lines 148–185, determining PDEs for $\xi$, $\phi_1$) | Excerpted determining system `determining_system_excerpt`, vanishing of `∂_f φ¹` (`phi0_f_partial_zero_of_ne_zero`), and full integration of $(\xi^1, \xi^2, \xi^3)$ in `xi_classification_of_ne_zero` for `a ≠ 0`. |
| [`SymmetryClassification.lean`](Papers/arxiv_2110_06849/SymmetryClassification.lean) | Section 2 (Theorem 2.1, Corollary 2.2, lines 169–218) | Normal form `phi0_normal_form_of_ne_zero`, general `a ≠ 0` classification `isPdePointSymmetryOn_viscoelasticPde_of_a_ne_zero`, full `C^3`/`C^∞` classification `isPdePointSymmetryOn_viscoelasticPde_iff` and `isPdePointSymmetryOn_viscoelasticPde_smooth_iff`, uniqueness `viscoelasticPde_symmetry_params_unique`, homogeneous Corollary 2.2 equivalence `isPdePointSymmetryOn_viscoelasticPde_homogeneous_iff`, inhomogeneous witness `genF2_t_sq_isSymmetry_not_homogeneous`, and degenerate-parameter scaling sharpness `genScale0` (`b = 0`) and `genWaveScale` (`a = 0`). |
| [`OptimalSystem.lean`](Papers/arxiv_2110_06849/OptimalSystem.lean) | Section 2 (Table 1), Section 3 (Eq. (11), Table 2, Theorem 3.1) | Five-dimensional symmetry algebra `SymmetryAlg` (`LieAlgebra.Euclidean (Fin 2) ℝ × (Fin 2 → ℝ)`), center `center_symmetryAlg_eq_span`, adjoint flows `adFlowX1`–`adFlowX5`, Table 2 actions, basis matrices, parameter elimination formulas, and optimal 1D systems `isOptimalOneDimSystem_repairedOptimalVectors` and `isOptimalSubalgebraSystem_repairedOptimalSubalgebras`. |
| [`SimilarityReduction.lean`](Papers/arxiv_2110_06849/SimilarityReduction.lean) | Section 4, Table 3, Table 4, Eq. (12) | Similarity projections `simMap1`–`simMap5` and sections `secMap1`–`secMap5`, invariant function characterizations `isInvariantH1_iff`–`isInvariantH5_iff`, exact reduced PDEs `reducedResidual1`–`reducedResidual5`, chain-rule equivalences `isViscoelasticSolution_comp_simMap1_iff`–`isViscoelasticSolution_comp_simMap5_iff`, rotational equivalences, and Table 4 refutations. |
