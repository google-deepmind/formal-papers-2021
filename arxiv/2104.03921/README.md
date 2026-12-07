# A Matrix with Sums of Catalan Numbers---LU-Decomposition and Determinant

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helmut Prodinger, *A matrix with sums of Catalan numbers---LU-decomposition and determinant* (`arXiv:2104.03921`).

## Formalization Notes

See `## Formalization Notes`.

## Source & Attribution

- **Title**: *A matrix with sums of Catalan numbers -- LU-decomposition and determinant*
- **Author(s)**: Helmut Prodinger
- **Copyright**: Copyright © 2021 Helmut Prodinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.03921 (`arXiv:2104.03921v2`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Let $C_n = \frac{1}{n+1}\binom{2n}{n}$ denote the $n$-th Catalan number (`catalan n`), and let $M_n(x)$ be the $n \times n$ matrix whose $(i, j)$ entry (in 0-based `Fin n` indexing) is $C_{i+j} + x C_{i+j+1}$. For $k, i \ge 1$, define
$$g(k) = \sum_{r=0}^k \binom{2k - r}{r} x^r, \qquad F(k, i) = \frac{1}{i(2i-1)}\binom{2i}{i-k}\sum_{r=0}^k \frac{1}{2k-r}\binom{2k-r}{r}\bigl(ri + 2ik^2 - ik - 2rk^2 + 2k^3 - k^2\bigr)x^r,$$
and the explicit triangular factors $L[i, k] = F(k, i) / g(k)$ and $U[k, j] = F(k, j) / g(k - 1)$ (in 1-based paper indexing, realized on `Fin n` via `(i.1 + 1, k.1 + 1)`).

This formalization proves every definition, simplification, LU-decomposition, and determinant identity in Sections 1–3 of `main.tex` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved hypotheses. All declarations live inside `namespace Papers.arxiv_2104_03921` and use canonical `Mathlib` and `TauCeti` carriers (`catalan`, `Nat.fib`, `Real.goldenRatio`, `Real.goldenConj`, `Matrix`, `Matrix.det`, `Matrix.IsLowerTriangular`, `Matrix.IsUpperTriangular`, and `Matrix.BlockUnitriangular`). As in the paper, the shifted matrix `catalanSumMatrix t n` is defined for general $t \ge 0$, while the LU-decomposition and determinant theorems address the $t = 0$ parametrized family `catalanParamMatrix n x` and its specialization $x = 1$.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2104_03921/Defs.lean` | `catalanSumMatrix`, `catalanParamMatrix`, `fibRecipPoly`/`fibRecipVal`, `gPoly`/`gVal`, `FCoeffInt`/`FPoly`/`FVal`, `LMatrix`, `UMatrix`, automatic lower/upper triangularity, and `xOfU` (`main.tex` Sections 1–2). |
| `Papers/arxiv_2104_03921/Simplification.lean` | Inverse map `uOfX` and bijection `xOfU_bijOn`, closed forms `gVal_xOfU` and `FVal_xOfU`, diagonal identity `FVal_diag_eq_gVal`, `LMatrix_blockUnitriangular`, `UMatrix_diag`, and `inv_gVal_mul_gVal_pred_xOfU` (`main.tex` Sections 2–3). |
| `Papers/arxiv_2104_03921/BinomialSums.lean` | `catalan_eq_choose_sub`, residue shift recurrence `bCoeff_sub_aCoeff_eq_succ`, and Vandermonde/telescoping evaluations `sum_ab_telescoping`, `sum_bCoeff_mul_bCoeff`, `sum_aa_add_bb_eq_catalan` (`main.tex` Section 2). |
| `Papers/arxiv_2104_03921/PartialFractions.lean` | Partial-fraction decomposition `term_partial_fraction_xOfU`, index-shift telescoping `sum_pfRes_telescoping` with `k = 0` boundary term `neg_pfResUpper_zero_div`, and `LMatrix_mul_UMatrix_xOfU` (`main.tex` Section 2). |
| `Papers/arxiv_2104_03921/LUDecomposition.lean` | Polynomial lift `luClearedPoly_eq` in `ℚ[X]`, main LU-decomposition theorems `LMatrix_mul_UMatrix_eq_catalanParamMatrix` and `catalanParamMatrix_LU_decomposition` over any field of characteristic zero (when `g(1, x), …, g(n, x)` are nonzero), unconditional `0 ≤ x` corollary, and `2 × 2` witness `lu_witness_dim2_at_one` (`main.tex` Sections 1–2). |
| `Papers/arxiv_2104_03921/Determinant.lean` | Diagonal product `prod_UMatrix_diag`, `det_catalanParamMatrix_of_field`, unconditional `CommRing` determinant `det_catalanParamMatrix`, golden-ratio evaluation `xOfU_neg_goldenRatio_sq` / `gVal_one_real_eq_fib` / `gVal_one_eq_fib`, and `det_catalanSumMatrix_zero` confirming $\det M_n(1) = F_{2n+1}$ (`main.tex` Section 3). |
| `Papers/arxiv_2104_03921.lean` | Umbrella module importing all six modules above. |
