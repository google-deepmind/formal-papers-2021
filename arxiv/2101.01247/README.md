# Formalization of *A Block Bidiagonalization Method for Fixed-Accuracy Low-Rank Matrix Approximation* (`arXiv:2101.01247v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithm invariants, block Golub–Kahan
bidiagonalization identities, deflated QR and basis-augmentation constructions, Frobenius
error-indicator accuracy bounds, truncated-SVD postprocessing theory, and asymptotic operation-cost
comparisons from Eric Hallman's paper on fixed-accuracy randomized block bidiagonalization
(`randUBV`).

## Formalization Notes

The notes below record one quantitative regime discrepancy identified while formalizing
`arXiv:2101.01247v2` (Eric Hallman, *A Block Bidiagonalization Method for Fixed-Accuracy Low-Rank
Matrix Approximation*). In the intended small-perturbation regime of the paper ($\varepsilon_{k+1} \ll 1$
and $\delta\sqrt{d} \ll \|\mathbf{A}\|_F$), the omitted higher-order factors do not affect the
qualitative behavior of the error indicator.

---

### 1. Section 4.1, Theorem 4.3 (Eq. (4.6))

- **Source location (`arXiv:2101.01247v2`)**: `main.tex`, lines
  400–442 (Theorem 4.3, Eq. (4.6), and proof step Eq. (4.9)).
- **Source statement**: Let $\mathbf{U}_{(k+1)}$, $\mathbf{B}_{k+1}'$, and $\mathbf{V}_{(k+1)}$ be
  produced with deflation tolerance $\delta \ge 0$, let $\varepsilon_{k+1}$ denote the local loss
  of orthogonality of $\mathbf{U}_{(k+1)}$ (Definition 4.1), assume $\mathbf{V}_{(k+1)}$ has
  orthonormal columns and $\mathbf{A}\mathbf{V}_{(k+1)} = \mathbf{U}_{(k+1)}\mathbf{B}_{k+1}' + \mathbf{D}_{k+1}$
  (Eq. (4.5), $\|\mathbf{D}_{k+1}\|_F \le \delta\sqrt{d}$) holds at each
  iteration with $d$ deflated columns removed from $\mathbf{U}_{(k+1)}$, and set
  $E = \|\mathbf{A}\|_F^2 - \|\mathbf{B}_k\|_F^2$. Eq. (4.6) asserts:
  $$
  \|\mathbf{A} - \mathbf{U}_{(k)}\mathbf{B}_k\mathbf{V}_{(k+1)}^T\|_F^2
  \le E + 4\varepsilon_{k+1}\|\mathbf{A}\|_F^2 + 2\delta\sqrt{d}(1 + 2\varepsilon_{k+1})\|\mathbf{A}\|_F.
  $$
- **Note**:
  In Eq. (4.9) and the subsequent norm-substitution step (`main.tex`, lines 425 and 439), the proof bounds
  $\|\mathbf{R}_{k+1}\|_F \|\mathbf{L}_{k+1}\|_F \le \|\mathbf{A}\|_F^2$,
  $\|\mathbf{B}_k\|_F^2 - \|\mathbf{U}_{(k)}\mathbf{B}_k\|_F^2 \le 2\varepsilon_{k+1}\|\mathbf{A}\|_F^2$,
  and $\|\mathbf{U}_{(k)}\mathbf{B}_k\|_F \le (1 + 2\varepsilon_{k+1})\|\mathbf{A}\|_F$ by
  substituting $\|\mathbf{B}_{k+1}'\|_F \le \|\mathbf{A}\|_F$ and $\|\mathbf{B}_k\|_F \le \|\mathbf{A}\|_F$.
  While $\|\mathbf{B}_{k+1}'\|_F \le \|\mathbf{A}\|_F$ holds in exact arithmetic when
  $\varepsilon_{k+1} = 0$ and $\mathbf{D}_{k+1} = \mathbf{0}$, under local loss of orthogonality
  $\varepsilon_{k+1} > 0$ and deflation residual $\mathbf{D}_{k+1}$ Lemma 4.2
  applied to $\mathbf{U}_{(k+1)}\mathbf{B}_{k+1}' = \mathbf{A}\mathbf{V}_{(k+1)} - \mathbf{D}_{k+1}$
  instead gives
  $$
  (1 - 2\varepsilon_{k+1})\|\mathbf{B}_{k+1}'\|_F^2
  \le \|\mathbf{U}_{(k+1)}\mathbf{B}_{k+1}'\|_F^2
  \le (\|\mathbf{A}\|_F + \delta\sqrt{d})^2.
  $$
  Two regime conditions are therefore left implicit in the verbatim display:
  1. **Local-orthogonality domain bound**: without bounding $\varepsilon_{k+1}$ away from $1/2$
     (specifically $\varepsilon_{k+1} < 1/2$, or $\varepsilon_{k+1} \le 1/8$ when $d = 0$ to absorb
     $(1 - 2\varepsilon_{k+1})^{-1}$ into the constant $4$), $\|\mathbf{B}_k\|_F$ can exceed
     $\|\mathbf{A}\|_F$ even with $d = 0$ and $\delta = 0$.
  2. **Cumulative deflation norm shift**: when $\delta\sqrt{d} > 0$, bounding $\|\mathbf{B}_k\|_F$
     via $\mathbf{A}\mathbf{V}_{(k+1)} = \mathbf{U}_{(k+1)}\mathbf{B}_{k+1}' + \mathbf{D}_{k+1}$
     replaces $\|\mathbf{A}\|_F$ by $\|\mathbf{A}\|_F + \delta\sqrt{d}$, contributing an additional
     quadratic $O(\delta^2 d)$ deflation term when $\delta\sqrt{d}$ is not small relative to
     $\|\mathbf{A}\|_F$.
- **Verified counterexamples (`Papers/arxiv-2101.01247/Errata.lean`, in `namespace Papers.arxiv_2101_01247`)**:
  All three counterexamples use $2 \times 2$ real matrices ($m = n = 2$, satisfying the standing
  assumption $m \ge n$), nonzero $\mathbf{A}$, block size $b = 1$, step $k = 1$, exact orthonormal
  columns in $\mathbf{V}_{(2)} = \mathbf{I}_2$, and exact satisfaction of Eq. (4.5) at every step:
  - `exists_counterexample_thm_accuracy_identity_fin_two`: on nonsingular
    $\mathbf{A} = \mathbf{I}_2$ with $\delta = 0$, $d = 0$, $\mathbf{D}_2 = \mathbf{0}$, and exact
    stepwise recurrences (including the reorthogonalized $\mathbf{V}$-step), $\varepsilon_2 = 8/9$
    gives LHS $= 1 > 1/9 =$ RHS.
  - `exists_counterexample_thm_accuracy_unit_cols_deflQR_fin_two`: on nonsingular
    $\mathbf{A} = \begin{psmallmatrix} 1 & 1 \\ 0 & 3 \end{psmallmatrix}$ with $\delta = 0$,
    $d = 0$, $\mathbf{D}_2 = \mathbf{0}$, exact unit-column blocks $\mathbf{U}_1, \mathbf{U}_2$,
    and `IsDeflQR` holding at both steps, $\varepsilon_2 = 4/5$ gives LHS $= 25 > 101/5 =$
    RHS.
  - `exists_counterexample_thm_accuracy_deflation_fin_two`: on nonzero
    $\mathbf{A} = \begin{psmallmatrix} 1 & 0 \\ 0 & 0 \end{psmallmatrix}$ with globally orthonormal
    $\mathbf{U}_{(2)}$ and $\mathbf{V}_{(2)}$ ($\varepsilon_2 = 0$), $\delta = 2$, and $d = 1$, a
    valid residual $\mathbf{D}_2$ ($\|\mathbf{D}_2\|_F = 2 \le \delta\sqrt{d}$) gives LHS
    $= 4 > -4 =$ RHS.
- **Amended statements (`Papers/arxiv-2101.01247/Accuracy.lean`, in `namespace Papers.arxiv_2101_01247`)**:
  - `IsRandUBVApproxState.frobenius_norm_sq_sub_le_of_factor_norms`: unconditional bound in terms of
    $\|\mathbf{B}_{k+1}'\|_F$ and $\|\mathbf{B}_k\|_F$ with zero additional hypotheses.
  - `IsRandUBVApproxState.frobenius_norm_sq_sub_le`: sharp bound purely in terms of
    $\|\mathbf{A}\|_F$, $\delta$, $d$, and $\varepsilon_{k+1}$ for all $\varepsilon_{k+1} < 1/2$:
    $$
    \|\mathbf{A} - \mathbf{U}_{(k)}\mathbf{B}_k\mathbf{V}_{(k+1)}^T\|_F^2
    \le E
        + \frac{3\varepsilon_{k+1}}{1 - 2\varepsilon_{k+1}}(\|\mathbf{A}\|_F + \delta\sqrt{d})^2
        + 2\delta\sqrt{d}\sqrt{\frac{1 + 2\varepsilon_{k+1}}{1 - 2\varepsilon_{k+1}}}(\|\mathbf{A}\|_F + \delta\sqrt{d}).
    $$
  - `IsRandUBVApproxState.frobenius_norm_sq_sub_le_no_deflation` and
    `IsRandUBVApproxState.frobenius_norm_sq_sub_le_of_norm_fullB_le`: exact source-form
    inequality whenever ($d = 0 \lor \delta = 0$) with $\varepsilon_{k+1} \le 1/8$, or whenever
    $\|\mathbf{B}_{k+1}'\|_F \le \|\mathbf{A}\|_F$.

## Source & Attribution

- **Title**: *A Block Bidiagonalization Method for Fixed-Accuracy Low-Rank Matrix Approximation*
- **Author**: Eric Hallman (North Carolina State University; research supported in part by the
  National Science Foundation through grant DMS-1745654)
- **Copyright**: Copyright © 2021 Eric Hallman (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2101.01247 (formalized version: `arXiv:2101.01247v2`);
  published in *SIAM Journal on Matrix Analysis and Applications* 43(2), 2022,
  https://doi.org/10.1137/21m1397866
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed "as-is" and without warranties or
  representations of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2101.01247/`
  (re-exported by `Papers/arxiv-2101.01247.lean`) together with `README.md` are an
  AI-generated mathematical formalization adapted from `arXiv:2101.01247v2` by translating its
  definitions, recurrences, theorems, and proofs into Lean 4. No endorsement by or affiliation with
  the original author or copyright holder is implied.

## Mathematical Scope & Foundations

All formalized statements are proved in **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero unproved
conjecture hypotheses:

- **Formalized deductive content (Sections 1–4 and Section 5.4)**:
  - Exact-arithmetic `QB` and incremental `randQB_EI` invariants and Frobenius error updates
    (Section 1, Eqs. (1.1)–(1.2); Section 2.1, Eq. (2.1) and Algorithm 2.1).
  - $k$-step block Golub–Kahan bidiagonalization (`bGKL`), three-term QR recurrence construction,
    projection identity $\mathbf{U}_{(k)}\mathbf{B}_k\mathbf{V}_{(k+1)}^T = \mathbf{U}_{(k)}\mathbf{U}_{(k)}^T\mathbf{A}$,
    exact Frobenius error identity $\|\mathbf{A} - \mathbf{U}_{(k)}\mathbf{B}_k\mathbf{V}_{(k+1)}^T\|_F^2 = \|\mathbf{A}\|_F^2 - \|\mathbf{B}_k\|_F^2$,
    and left/right block Krylov subspace equalities under nonsingular bidiagonal blocks
    (Section 2.2, Eqs. (2.5) and (2.6), Algorithm 2.2), building
    on reusable infrastructure in
    `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BlockGolubKahan`.
  - Column-pivoted deflated QR (`deflQR`, Algorithm 3.1), constructive existence for every
    real matrix and tolerance $\delta \ge 0$, orthonormal columns, and residual bound
    $\|\mathbf{X} - \mathbf{Q}\mathbf{R}\|_F \le \delta\sqrt{p - s}$ (Section 3.3 and Section 4.1).
  - Orthonormal block augmentation after deflation, containment of $\mathrm{Span}(\mathbf{V}_{(k+1)})$
    in a sum of right block Krylov subspaces of decreasing degree, and $2 \times 2$ identity-matrix
    stagnation vs. exact single-step augmented recovery (Section 1.1 and Section 3.4).
  - Local loss of orthogonality $\varepsilon_k$ (Definition 4.1), conformal block-bidiagonal Frobenius
    norm distortion $\|\mathbf{U}_{(k)}\mathbf{B}_k\|_F^2 = (1 + \theta)\|\mathbf{B}_k\|_F^2$ with
    $|\theta| \le 2\varepsilon_k$ (Lemma 4.2), derivation of the cumulative deflated relation
    $\mathbf{A}\mathbf{V}_{(k+1)} = \mathbf{U}_{(k+1)}\mathbf{B}_{k+1}' + \mathbf{D}_{k+1}$ with
    $\|\mathbf{D}_{k+1}\|_F \le \delta\sqrt{d}$ from step-by-step `deflQR` recurrences
    (Eq. (4.5)), and sharp repaired plus conditional forms of the `randUBV` error-bound
    theorem (Theorem 4.3, Eq. (4.6)) alongside $2 \times 2$ domain-sharpness
    counterexamples (`## Formalization Notes`).
  - Truncated-SVD postprocessing $\mathbf{U}\mathbf{B}_t\mathbf{V}^T$ (`Postprocessing of B`,
    Section 4.2), two-stage stopping/truncation tolerance bounds ($\tau_{\mathrm{stop}} \le \tau_{\mathrm{err}}$,
    Section 5.4), exact Pythagorean error splitting and subspace Eckart–Young optimality under
    $\mathbf{U}^T\mathbf{A} = \mathbf{B}\mathbf{V}^T$, and asymptotic FLOP cost models (Eqs. (2.2),
    (2.3), (2.7), and (4.1)) establishing $T_{\mathrm{randUBV}} \le T_{\mathrm{randQB\_EI}}$
    (and strict inequality for $m \ge n$, $t \ge 2$, $n, \ell \ge 1$, $C_{\mathrm{mul}} > 0$ even
    at $p = 0$).
- **Non-deductive empirical content outside theorem scope**:
  - Empirical MATLAB runtime and convergence benchmarks on synthetic $2000 \times 2000$ and
    $4000 \times 4000$ test matrices, a dense grayscale image matrix, and the SuiteSparse matrix
    `lp_cre_b` (Sections 5.1–5.4 tables/plots), as well as qualitative floating-point heuristics on
    clustered singular values and partial reorthogonalization (Sections 3.1–3.2 and 6).

## Section-to-Module Mapping

All declarations in `Papers/arxiv-2101.01247/` are exported inside `namespace Papers.arxiv_2101_01247`.

| Paper Section (`arXiv:2101.01247v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 & §2.1 (`QB` & `randQB_EI`, Eqs. (1.1)–(1.2), Eq. (2.1), Algorithm 2.1) | `Papers/arxiv-2101.01247/Defs.lean`, `Papers/arxiv-2101.01247/Background.lean` | `IsExactQB`, `IsExactRandQBEI`, `IsExactQB.frobenius_norm_sq_sub_eq`, `IsExactRandQBEI.step` |
| §2.2 (`bGKL`, Eqs. (2.5)–(2.6), Algorithm 2.2) | `PaperLib/NumericalAnalysis/LinearAlgebra/Krylov/BlockGolubKahan.lean`, `Papers/arxiv-2101.01247/Background.lean` | `Matrix.IsBlockGolubKahan`, `isBlockGolubKahan_of_recurrence`, `isExactRandUBV_projection_eq`, `isExactRandUBV_errorEstimate`, `isExactRandUBV_krylov_eq` |
| §3.3 (`deflQR`, Algorithm 3.1) | `Papers/arxiv-2101.01247/Defs.lean`, `Papers/arxiv-2101.01247/Background.lean` | `IsDeflQR`, `deflQRError`, `IsDeflQR.frobenius_norm_deflQRError_le`, `exists_isDeflQR` |
| §3.4 (Basis augmentation & Krylov sums) | `Papers/arxiv-2101.01247/Accuracy.lean` | `exists_orthonormal_augmentation`, `augmented_krylov_range_le`, `exists_augmented_identity_krylov_fin_two` |
| §4.0 & §4.1 (Algorithm 4.1, Definition 4.1, Lemma 4.2, Eq. (4.5), Theorem 4.3) | `Papers/arxiv-2101.01247/Defs.lean`, `Papers/arxiv-2101.01247/Accuracy.lean`, `Papers/arxiv-2101.01247/Errata.lean` | `Matrix.localOrthLoss`, `IsRandUBVApproxState`, `isRandUBVApproxState_of_deflQR_recurrence`, `exists_frobenius_norm_sq_mul_randUBVPrefixB`, `IsRandUBVApproxState.frobenius_norm_sq_sub_le`, `IsRandUBVApproxState.frobenius_norm_sq_sub_le_no_deflation` |
| §2.1, §2.2, §4.0, §4.2 & §5.4 (Postprocessing & FLOP cost models) | `Papers/arxiv-2101.01247/Postprocessing.lean` | `rank_randUBVPostprocessed_le`, `frobenius_norm_sub_randUBVPostprocessed_le`, `frobenius_norm_sub_randUBVPostprocessed_le_of_stop_tol`, `frobenius_norm_sq_sub_randUBVPostprocessed_eq_of_proj`, `frobenius_norm_sub_randUBVPostprocessed_le_of_rank_le`, `randUBVCost_lt_randQBEICost` |
| Umbrella export | `Papers/arxiv-2101.01247.lean` | Public re-export of all paper modules |
