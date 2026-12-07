# Eigenvalue inequalities for positive block matrices with the inradius of the numerical range

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jean-Christophe Bourin and Eun-Young Lee, *"Eigenvalue inequalities for
positive block matrices with the inradius of the numerical range"* (`arXiv:2111.15180v1`).

## Source & Attribution

- **Title**: Eigenvalue inequalities for positive block matrices with the inradius of the numerical range
- **Authors / Creators**: Jean-Christophe Bourin, Eun-Young Lee
- **Source**: [https://arxiv.org/abs/2111.15180](https://arxiv.org/abs/2111.15180) (`arXiv:2111.15180v1`, `math.FA`, 2021-11-30)
- **Copyright**: Copyright © 2021 Jean-Christophe Bourin and Eun-Young Lee
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
- **Warranty Disclaimer**: The original work is provided without warranties under CC BY 4.0 §5 (see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization adapted from the LaTeX source of `arXiv:2111.15180v1` (mathematical definitions, statements, and proofs translated and formalized in Lean 4).
- **Non-Endorsement**: No endorsement of this formalization by the original authors is implied.

## Overview & Proof Status

Every definition, proposition, theorem, lemma, and corollary in Sections 1–3 of `arXiv:2111.15180v1` is formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no extra axioms.

- **Shared matrix-analysis foundations** (`PaperLib.Analysis.Matrix.NumericalRangeWidth` and `PaperLib.Analysis.Matrix.EllipticalRangeWidth`): directional width $\omega_\theta(S)$, numerical-range width $\omega(X)$, indiameter $\delta(X)$, inradius $\varepsilon(X)$, elliptical width $\delta_2(X)$, essentially Hermitian matrices, $2 \times 2$ elliptical-range diameter/inradius formulas, the contraction bound $\delta(Y) \le \|Y\|_\infty$, the scalar-distance bound $\delta_2(X) \le \mathrm{dist}(X, \mathbb{C}I)$, and the open definitions `Matrix.BourinLeeSharpnessQuestion`, `Matrix.BourinLeeSharpnessZeroQuestion`, and `Matrix.BourinLeeEssentialHermitianConjecture`.
- **Section 1 & Weyl boundary case** ([`Papers/arxiv_2111_15180/BlockWidthBounds.lean`](Papers/arxiv_2111_15180/BlockWidthBounds.lean)):
  - Theorem 1.1 (`bourin_mhanna_unitarilyInvariantSeminorm`, `bourin_mhanna_l2_opNorm`) and sharpness witness (`bourin_mhanna_equality_witness`).
  - Bourin–Lee block unitary decomposition (`bourin_lee_block_unitary_decomp`) and the boundary case $j = n - 1$ (`eigenvalues₀_fromBlocks_last_le`).
- **Section 2 — Eigenvalue inequalities** ([`Papers/arxiv_2111_15180/EigenvalueInequalities.lean`](Papers/arxiv_2111_15180/EigenvalueInequalities.lean)):
  - Theorem 2.1 (`eigenvalues₀_fromBlocks_le_add_ellipticalWidth`, `eigenvaluesInc_fromBlocks_le_add_ellipticalWidth`).
  - Corollary 2.2 (`eigenvalues₀_fromBlocks_le_add_infDist_scalar`) and scalar perturbation of a contraction (`infDist_scalar_le_one_of_eq_smul_one_add`, `eigenvalues₀_fromBlocks_le_add_one_of_eq_smul_one_add`).
  - Corollary 2.3 (`eigenvalues₀_conjTranspose_mul_self_add_le`).
  - Corollary 2.4 (`eigenvalues₀_fromBlocks_le_add_of_isStarNormal_spectrum_subset_closedBall`).
  - Question 2.5 implication (`sharpnessZeroQuestion_imp_sharpnessQuestion`).
- **Section 3 — Operator norm, Frobenius norm, and essential Hermitian bounds** ([`Papers/arxiv_2111_15180/NormCharacterization.lean`](Papers/arxiv_2111_15180/NormCharacterization.lean)):
  - Theorem 2.1 at $j = 0$ (`l2_opNorm_fromBlocks_le_add_ellipticalWidth`) and Corollary 2.3 at $j = 0$ (`l2_opNorm_conjTranspose_mul_self_add_le`).
  - Corollary 3.1 (`l2_opNorm_fromBlocks_le_add_of_isStarNormal_spectrum_subset_closedBall`).
  - Conjecture 3.3 (`essentiallyHermitian_implies_forall_posSemidef_l2_opNorm_le`, `bourinLeeEssentialHermitianConjecture_iff`).
  - Proposition 3.4 and trace inequality (`re_trace_conjTranspose_mul_self_le_re_trace_mul_of_isStarNormal`, `frobenius_norm_fromBlocks_le_of_isStarNormal`, `forall_posSemidef_fromBlocks_frobenius_norm_le_iff_isStarNormal`).
  - Corollary 3.5 (`l2_opNorm_hermitian_conjugate_sum_le`).
- **Section 3 — Hayashi's normality criterion** ([`Papers/arxiv_2111_15180/HayashiNormCharacterization.lean`](Papers/arxiv_2111_15180/HayashiNormCharacterization.lean)):
  - Theorem 3.2 (`isStarNormal_of_forall_posSemidef_fromBlocks_l2_opNorm_le`).
- **Section 3 — Functional-calculus and numerical-range inradius lower bounds** ([`Papers/arxiv_2111_15180/InradiusLowerBounds.lean`](Papers/arxiv_2111_15180/InradiusLowerBounds.lean)):
  - Corollary 3.6 (`cfc_ellipticalWidth_ge`, `ellipticalWidth_ge_sub_l2_opNorm_cfc`).
  - Proposition 3.8 and inradius corollary (`ellipticalWidth_ge_two_mul_l2_opNorm_sub`, `numericalRangeInradius_ge_l2_opNorm_sub_half`).
  - Corollary 3.7 and $2 \times 2$ equality at $a = \mathrm{Tr}(X)/2$ (`numericalRangeInradius_ge_sub_l2_opNorm`, `fin_two_numericalRangeInradius_eq_sub_l2_opNorm_trace`).

Remark 3.9 notes that the results extend to operators on infinite-dimensional separable Hilbert spaces; the paper's formal statements and proofs are set in $M_n(\mathbb{C})$ (`Matrix (Fin n) (Fin n) ℂ`), which is formalized across all modules above.
