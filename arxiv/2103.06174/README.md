# Some Matrix Inequalities of Log-Majorization Type (`arXiv:2103.06174v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Dimension Bound in Hua's Equality Characterization (Theorem 4.1)

- **Location in compiled source**: `main.tex`, Section 4, Theorem 4.1 and Eq. (4.1), under the standing assumption `"Through the paper, let n be a positive integer"` (Section 2).
- **Statement in source**: For $A, B \in \mathcal{SC}_{n \times n}$,
  $$\det(I - A^* A)\det(I - B^* B) + |\det(A - B)|^2 \le |\det(I - A^* B)|^2,$$
  followed by `"Equality in (4.1) holds if and only if A = B."`
- **Discrepancy at $n = 1$**: For $n = 1$ and scalar contractions $A = (a), B = (b) \in \mathcal{SC}_{1 \times 1}$ ($|a|, |b| < 1$), the algebraic identity
  $$(1 - |a|^2)(1 - |b|^2) + |a - b|^2 = 1 - \bar{a}b - a\bar{b} + |a|^2|b|^2 = |1 - \bar{a}b|^2$$
  shows that equality holds identically for **all** $A, B \in \mathcal{SC}_{1 \times 1}$, regardless of whether $A = B$. In Hua's original paper (*Acta Math. Sinica* 5 (1955), Theorems 1 and 2), the strict equality characterization requires $n \ge 2$.
- **Counterexample and formalization**:
  - **Counterexample (`n = 1`)**: [`Papers.arxiv_2103_06174.hua_det_inequality_fin_one_counterexample`](Papers/arxiv_2103_06174/HuaMarcus.lean) exhibits $A = (0)$ and $B = (1/2)$ in $\mathcal{SC}_{1 \times 1}$ (`IsStrictContractive A`, `IsStrictContractive B`) with $A \ne B$ for which equality holds, and [`Papers.arxiv_2103_06174.hua_det_inequality_fin_one_eq`](Papers/arxiv_2103_06174/HuaMarcus.lean) proves the algebraic equality identity for all $1 \times 1$ matrices.
  - **Amended Theorems (`n ≥ 2` and `n ≥ 1`)**: [`Papers.arxiv_2103_06174.hua_det_inequality_eq_iff`](Papers/arxiv_2103_06174/HuaMarcus.lean) proves that for all $n \ge 2$ and all $A, B \in \mathcal{SC}_{n \times n}$, equality in Hua's determinant inequality holds if and only if $A = B$; [`Papers.arxiv_2103_06174.hua_det_inequality_eq_iff_of_one_le`](Papers/arxiv_2103_06174/HuaMarcus.lean) records the full sharp characterization $n = 1 \lor A = B$ under the standing assumption $n \ge 1$.

## Source & Attribution

- **Title**: *Some matrix inequalities of log-majorization type*
- **Author(s)**: Bo-Yan Xi, Fuzhen Zhang
- **Copyright**: Copyright © 2021 Bo-Yan Xi, Fuzhen Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.06174v1 (`arXiv:2103.06174v1`, submitted 2021-03-10); DOI: https://doi.org/10.4153/s0008439521000102; Canadian Mathematical Bulletin
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and counterexamples in the compiled LaTeX source (`main.tex`, `arXiv:2103.06174v1`) over arbitrary `RCLike` scalar fields (`ℝ` and `ℂ`). Every declaration is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

### Reusable Matrix Analysis Prerequisites (`PaperLib`)

General textbook spectral and determinant results cited by the paper are formalized as universe-polymorphic library modules under `PaperLib/Analysis/Matrix/`:

- [`PaperLib/Analysis/Matrix/MultiplicativeMinimax.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/MultiplicativeMinimax.lean): Loewner determinant monotonicity (`Matrix.PosSemidef.det_le_det_of_le`), Minkowski's determinant inequality (`Matrix.PosSemidef.re_det_rpow_add_ge`), Fan's partial-isometry determinant bound (`Matrix.PosSemidef.prod_rev_eigenvalues₀_le_det_conjTranspose_mul_mul`), and the Amir-Moéz–Hoffman multiplicative minimax theorem (`Matrix.PosSemidef.prod_eigenvalues₀_eq_sSup_sInf_det`).
- [`PaperLib/Analysis/Matrix/ProductEigenvalues.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/ProductEigenvalues.lean): Eigenvalues of positive semidefinite matrix products (`Matrix.PosSemidef.mulEigenvalues₀`), Fiedler's trailing eigenvalue product inequality (`Matrix.PosSemidef.fiedler_prod_rev_eigenvalues₀_add`), and the Lidskiĭ–Wang–Zhang subsequence product eigenvalue inequalities (`Matrix.PosSemidef.prod_mulEigenvalues₀_le`, `Matrix.PosSemidef.le_prod_mulEigenvalues₀`).

### Paper Modules (`namespace Papers.arxiv_2103_06174`)

| Module | Source Correspondence (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2103_06174/Defs.lean) | Sections 1–2, Section 4 (contractive matrix definitions) | `IsContractive`, `IsStrictContractive`, `singularValue₀`, `finIdx` |
| [`ScalarBounds.lean`](Papers/arxiv_2103_06174/ScalarBounds.lean) | Lemma 2.3, Eq. (2.4) (Hartfiel), Lemma 3.1 | `prod_add_ge_prod_add_prod_add_geom`, `rpow_add_rpow_pow_ge`, `hartfiel_det_add_ge`, `partial_isometry_diag_det_ge` |
| [`MainResults.lean`](Papers/arxiv_2103_06174/MainResults.lean) | Eq. (1.2) (Oppenheim), Theorem 3.1, Corollaries 3.1–3.3, Section 3 Remarks | `spectral_flag_det_ge`, `subsequence_rpow_eigenvalues_add_ge`, `subsequence_eigenvalues_add_ge`, `oppenheim_trailing_rpow_eigenvalues_add_ge`, `leading_rpow_eigenvalues_add_ge`, `two_eigenvalues_add_ge`, `fiedler_trailing_eigenvalues_add_ge`, `trailing_eigenvalues_add_geom_ge`, `leading_eigenvalues_add_geom_ge`, `counterexample_pointwise_subsequence_add`, `counterexample_leading_pointwise_add` |
| [`HuaMarcus.lean`](Papers/arxiv_2103_06174/HuaMarcus.lean) | Theorem 4.1 (Hua, Eqs. (4.1)–(4.2)), Theorem 4.2 & Eq. (4.5) (Marcus), Theorem 4.3, Corollary 4.1 | `hua_matrix_identity`, `subsequence_singularValues_sub_strictContraction_ge`, `hua_det_inequality_refined`, `hua_det_inequality`, `hua_det_inequality_weak`, `hua_det_inequality_fin_one_counterexample`, `hua_det_inequality_fin_one_eq`, `hua_det_inequality_eq_iff`, `hua_det_inequality_eq_iff_of_one_le`, `marcus_singularValues_inequality`, `marcus_eigenvalues_inequality` |
| [`HuaMarcusReversal.lean`](Papers/arxiv_2103_06174/HuaMarcusReversal.lean) | Eq. (4.3) (Zhang), Theorem 4.4, Corollary 4.2 | `zhang_matrix_identity`, `subsequence_singularValues_sub_upper_bound`, `hua_det_reversal_refined`, `zhang_det_reversal`, `hua_marcus_nonvacuity_witness` |
