# Formalization of arXiv:2104.05323

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Characterization of Decomposition of Matrix Multiplication Tensors*
- **Author(s)**: Petr Tichavský
- **Copyright**: Copyright © 2021 Petr Tichavský (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.05323 (`arXiv:2104.05323v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, unconditional Lean 4 formalization of Petr Tichavský's paper *"Characterization of Decomposition of Matrix Multiplication Tensors"* (`arXiv:2104.05323`). All public declarations live in `namespace Papers.arxiv_2104_05323` and are re-exported by `Papers/arxiv_2104_05323.lean`.

The formalization is organized into five leaf modules:

1. **`Papers/arxiv_2104_05323/Defs.lean`** — Matrix multiplication tensors `mmTensor`, rank-`R` CP tensors `cpTensor`, exact CP decomposition predicate `IsCPDecomp`, factor slices `sliceA`/`sliceB`/`sliceC`, column-major vectorization `vecMat`/`unvecMat`, auxiliary matrices `auxF` and `auxG`, quadratic criterion `cpCriterion`, vector signature `signature`, signature matrices `signatureMatH`, generalized signature `genSignature`, rank signatures `rankSignatureA`/`rankSignatureB`/`rankSignatureC`, augmented ALS objective `augCriterion` and linear system `augSystemMat`/`augSystemRhs`, De Groote group actions `deGrooteA`/`deGrooteB`/`deGrooteC`/`deGrooteAct`, equivalence relations `DeGrooteEquiv`/`FullDeGrooteEquiv`, and upper/lower basis representations `HasUpperLowerBasis`.
2. **`Papers/arxiv_2104_05323/Formulation.lean`** — Problem formulation (Sections 2, 3, 4.3, and Appendices A–D): equivalence with bilinear matrix multiplication (`isCPDecomp_iff_mulVec`), Gaussian expectation identity (Lemma 1 over i.i.d. standard normal matrices `stdGaussianMatrixMeasure`), Frobenius norm expansion (Lemma 2), nonnegativity and exactness characterization (Proposition 1), ALS normal equations and closed-form minimizer (Lemma 3), and signature-constrained ALS quadratic form and closed-form minimizer (Lemma 4).
3. **`Papers/arxiv_2104_05323/Signature.lean`** — De Groote invariance and structural theory (Sections 4–5 and Appendix C): invariance of `IsCPDecomp`, vector signature (Proposition 2), tensor inner product characterization (Proposition 3), Hadamard-square characterization (Proposition 4), integrality obstruction for non-integer signatures (`not_fullDeGrooteEquiv_int_of_nonint_signature`), generalized signature invariance, pairwise trace `tr(H_r H_s)` invariance, rank signature invariance, upper/lower basis transformations, cyclic symmetry of `T_{NNN}`, and Kronecker product composition of CP decompositions together with multiplicativity of vector and rank signatures.
4. **`Papers/arxiv_2104_05323/Examples.lean`** — Concrete tensor decompositions (Sections 4.1, 5, 6.1, and 6.2): bridge from `PaperLib.LinearAlgebra.Matrix.BilinearScheme` (`Matrix.BilinearMulScheme.SatisfiesBrent` and `strassen`) to `T_{222}`, Strassen's rank-7 decomposition and its Kronecker square `T_{444}` (rank 49), the cyclic ternary rank-23 decomposition of `T_{333}` with its full `4 × 23` signature matrix `S` and `3 × 6` upper/lower bases `(L_A, U_A)`, and the 4-parameter cyclically symmetric rank-23 family `t333Param` over any field `K` (including proof that `(1,1,1,1)` and `(2,1,1,1)` share vector and generalized signatures yet are not equivalent under `FullDeGrooteEquiv`).
5. **`Papers/arxiv_2104_05323/Tensor336.lean`** — Both exact rank-40 rational decompositions of `T_{336}` from Appendix E (Sections 4.1, 6.3, and Table 1): exactness over `ℚ`, non-integer signature `(3/2)^16, (5/4)^24`, nonzero counts `(192, 384, 384)` vs. `(144, 192, 312)`, rank signatures (`A`: sixteen 2s and twenty-four 1s; `B` and `C`: all 3s), and proof that neither decomposition is De Groote-equivalent to any integer decomposition over `ℚ`.

## Main Results

| Paper Reference | Description | Lean Declaration(s) |
| --- | --- | --- |
| Sec. 2, eqs. (1)–(9) | Bilinear matrix multiplication equivalence | `isCPDecomp_iff_mulVec` |
| Sec. 3, Lemma 1 (App. A) | Expected squared Frobenius error on i.i.d. `N(0,1)` matrices | `stdGaussianMatrixMeasure`, `lemma1_gaussian_expectation` |
| Sec. 3, Lemma 2 (App. B) | Frobenius norm identity `‖T - ⟦A,B,C⟧‖_F^2 = PQS - 2 tr(Fᵀ C) + tr(C G Cᵀ)` | `lemma2_cpCriterion_eq_frobSq` |
| Sec. 3, Proposition 1 | Nonnegativity and zero-iff-exact-CP criterion | `proposition1_nonneg`, `proposition1_eq_zero_iff` |
| Sec. 3, Lemma 3 (App. D) | Unconstrained ALS normal equations `C G = F` and closed-form minimizer `C = F G⁻¹` | `auxG_posSemidef`, `lemma3_isMin_iff`, `lemma3_minimizer` |
| Sec. 4, eqs. (19)–(21) | De Groote group action and invariance of `IsCPDecomp` | `deGrooteAct`, `deGrooteAct_mul`, `isCPDecomp_deGrooteAct_iff`, `isCPDecomp_of_fullDeGrooteEquiv` |
| Sec. 4, Proposition 2 (App. C) | Invariance of vector signature under De Groote transformations | `proposition2_signature_deGrooteAct`, `signature_fullDeGrooteEquiv` |
| Sec. 4, Proposition 3 | Signature equals tensor inner product `⟨T, T_r⟩` | `proposition3_signature_eq_inner`, `sum_signature_eq` |
| Sec. 4, Proposition 4 | Signature equals Hadamard square `(Cᵀ C) ⊙ G` column sums for exact CP decompositions | `mul_auxG_eq_auxF_of_isCPDecomp`, `proposition4_signature_eq_hadamard` |
| Sec. 4.1, integrality obstruction | Non-integer signature precludes De Groote equivalence to any integer decomposition | `signature_int_of_int_factors`, `not_fullDeGrooteEquiv_int_of_nonint_signature` |
| Sec. 4.2, generalized signature | `H_r = C_r B_r A_r` similarity and `charpoly(H_r)` invariance | `signatureMatH_deGrooteAct`, `genSignature_deGrooteAct`, `genSignature_fullDeGrooteEquiv`, `exists_trace_H_mul_H_of_fullDeGrooteEquiv` |
| Sec. 4.3, Lemma 4 (App. D) | Signature-constrained ALS quadratic form and closed-form minimizer | `augCriterion_quadratic_form`, `augSystemMat_posDef_of_auxG_posDef`, `lemma4_isMin_iff`, `lemma4_minimizer` |
| Sec. 5, rank signature | Slice rank invariance under De Groote transformations | `rankSignatureA_deGrooteAct`, `rankSignatureB_deGrooteAct`, `rankSignatureC_deGrooteAct` |
| Secs. 4.1, 5 & 6.2 | Strassen `T_{222}` (rank 7) and Kronecker square `T_{444}` (rank 49) | `isCPDecomp_of_satisfiesBrent`, `isCPDecomp_strassen`, `signature_strassen`, `rankSignature_strassen`, `isCPDecomp_kronDecomp`, `signature_kronDecomp`, `rankSignatureA_kronDecomp`, `isCPDecomp_doubleStrassen`, `doubleStrassen_signature_counts`, `doubleStrassen_rankSignature_eq_signature` |
| Secs. 5, 5.1, 5.3 & 6.1 | Cyclic ternary rank-23 `T_{333}` decomposition, matrix `S`, and bases `(L_A, U_A)` | `isCPDecomp_cyclic_shift`, `isCPDecomp_t333Cyclic`, `t333Cyclic_ternary`, `t333Cyclic_nnz`, `signature_t333Cyclic`, `rankSignatureA_t333Cyclic`, `rankSignatureBC_t333Cyclic`, `hasUpperLowerBasis_deGrooteA`, `hasUpperLowerBasis_t333Cyclic` |
| Sec. 5.2 | 4-parameter cyclically symmetric rank-23 `T_{333}` family over any field `K` | `isCPDecomp_t333Param`, `signature_t333Param`, `t333Param_ternary_of_pm_one`, `t333Param_same_signatures_not_fullDeGrooteEquiv` |
| Secs. 4.1, 6.3, Table 1 & App. E | Rank-40 rational decompositions A & B of `T_{336}` with signature `(3/2)^16, (5/4)^24` | `isCPDecomp_t336DecompA`, `signature_t336DecompA`, `t336DecompA_nnz`, `rankSignature_t336DecompA`, `not_fullDeGrooteEquiv_int_t336DecompA`, `isCPDecomp_t336DecompB`, `signature_t336DecompB`, `t336DecompB_nnz`, `rankSignature_t336DecompB`, `not_fullDeGrooteEquiv_int_t336DecompB` |

## Upstream Dependencies

- **`CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic`**: `Cslib.Tensor`, `Cslib.Tensor.mm`, `Cslib.Tensor.reindex` (used directly as the carrier for `mmTensor`, `cpTensor`, `rankOneTensor`, `tensorInner`, and `tensorFrobSq`).
- **`PaperLib.LinearAlgebra.Matrix.CrossApproximation`**: `Matrix.khatriRao`, `Matrix.khatriRao_apply`, `Matrix.transpose_khatriRao_mul_khatriRao` (used for mode-3 matricizations `cpMat3`, `auxG_eq_transpose_khatriRao_mul`, and `auxF_eq_mmMat3_mul_khatriRao`).
- **`PaperLib.LinearAlgebra.Matrix.BilinearScheme`**: `Matrix.BilinearMulScheme`, `SatisfiesBrent`, `strassen`, `satisfiesBrent_strassen`, `isTernary_strassen` (bridged via `ofSchemeA`/`ofSchemeB`/`ofSchemeC` and `isCPDecomp_of_satisfiesBrent`).
- **`Mathlib`**: finite-dimensional matrices, Kronecker products, Hadamard products, determinants, characteristic polynomials (`Matrix.charpoly`), matrix rank (`Matrix.rank`), positive (semi)definiteness (`Matrix.PosSemidef`, `Matrix.PosDef`), and Gaussian product measures (`ProbabilityTheory.gaussianReal`, `MeasureTheory.Measure.pi`).

## Formalization Notes

During formalization of the source preprint (`arXiv:2104.05323`), four minor subtleties were identified and resolved with explicit hypotheses or formal witnesses:

1. **Positive semidefiniteness vs. invertibility of `G = (B ⊙ A)ᵀ (B ⊙ A)` in Lemma 3 (Appendix D)**: The source proof remarks that `G` is positive definite, whereas in full generality `G = (B ⊙ A)ᵀ (B ⊙ A)` is always positive semidefinite (`auxG_posSemidef`) and can be singular when columns of `B ⊙ A` are linearly dependent (for example, nonzero all-ones `4 × 2` factor matrices, formalized in `auxG_not_always_posDef`). Accordingly, `lemma3_isMin_iff` characterizes minimizers unconditionally via the normal equation `C G = F`, while `lemma3_minimizer` states the closed-form solution `C = F G⁻¹` under the explicit hypothesis `IsUnit (auxG A B).det`. Proposition 4 (`mul_auxG_eq_auxF_of_isCPDecomp` and `proposition4_signature_eq_hadamard`) holds unconditionally without requiring `G` to be invertible.
2. **Nonnegative weights and invertibility in Lemma 4 (Section 4.3 & Appendix D)**: Minimizing the penalized objective `J(C) + ∑_r w_r (s_r - s_r⁰)^2` via the linear system `(G ⊗ I_{SP} + M) vec(C) = vec(F) + M_0` requires `0 ≤ w r` for convexity and invertibility `IsUnit (augSystemMat A B w).det` for the unique closed-form solution. Both hypotheses are stated explicitly in `lemma4_isMin_iff` and `lemma4_minimizer`, and `augSystemMat_posDef_of_auxG_posDef` proves that `(auxG A B).PosDef` together with `∀ r, 0 ≤ w r` suffices to guarantee positive definiteness (and hence invertibility) of `augSystemMat A B w`.
3. **Minor typographical indexing slips in the preprint**: In the source LaTeX, a few displayed formulas contain small index typos that do not affect the mathematical results: the sum upper bound in eq. (4) for the matrix product `Z_{ps}` (written `S` where `Q` is intended), the column index `β = (s'-1)S+s` in `T_{αβγ}` (where `(q'-1)S+s` is intended), the identity-matrix subscripts in the De Groote transformation equations (using `I_T`/`I_S` where `I_S, I_Q, I_Q` are intended), and the basis update labels `(U_A, L_C)` for generator (1) in Section 5.1 (where `(L_A, U_B)` transform). All Lean definitions and theorems use the mathematically consistent dimensions and indices.
4. **Vector and generalized signatures are not complete invariants (Section 4 & Section 5.2)**: Consistent with the discussion in Section 4 and Section 5.2, the rational decompositions `t333Param 1 1 1 1` and `t333Param 2 1 1 1` of `T_{333}` have identical vector signatures and identical generalized signatures (all 23 characteristic polynomials coincide), yet `t333Param_same_signatures_not_fullDeGrooteEquiv` formally proves that they are not equivalent even under `FullDeGrooteEquiv`, separated by the pairwise trace invariant `tr(H_3 H_15) = 3` versus `tr(H_{r_1} H_{r_2}) ≤ 2`.
