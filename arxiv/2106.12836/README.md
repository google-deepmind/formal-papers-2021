# Sparse Approximate Inverse for Triangular Matrices Based on Jacobi Iteration

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhongjie Lu, *"A sparse approximate inverse for triangular matrices based on Jacobi iteration"* (`arXiv:2106.12836v2`, math.NA, updated `2021-11-18`; initial `v1` submitted `2021-06-24`; source file `SAIT.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A sparse approximate inverse for triangular matrices based on Jacobi iteration*
- **Author(s)**: Zhongjie Lu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2106.12836 (`arXiv:2106.12836`, staged `arXiv:2106.12836v2`, updated `2021-11-18`; initial `v1` submitted `2021-06-24`); arXiv math.NA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled mathematical content**: Formalizes all mathematical constructions, algorithms, structural theorems, perturbation bounds, and analytical PDE discretizations in `SAIT.tex` (`arXiv:2106.12836v2`, Sections 1–5 and Appendix A up to `\end{document}`, excluding commented/unreferenced TeX blocks and absent external `SAIT_Thr.m` / `figs/*.eps` assets; Section 5 is a prose summary).
- **Numerical experiments note**: Empirical Matlab CPU/GPU timing measurements, SuiteSparse benchmark tables (Tables 1–6 and Figures 1–7), and numerical LOBPCG convergence runs in Section 4 are empirical computer experiments rather than proved theorems; the formalization establishes the underlying `ILU(0)`–SAIT preconditioning equivalences, `L2Operator`-norm approximation bounds, the `10^6`-row 3D Dirichlet Laplacian (`m = 100`, `h = 1 / 101`) with exact discrete sine eigenpairs and Conjugate Gradient Chebyshev convergence rates, and the solver runtime trade-off model.

## Module Structure

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2106_12836/TriangularJacobi.lean` | Sections 1–2 | Forward/backward substitution (`mulVec_eq_iff_forwardSubst`, `mulVec_eq_iff_backwardSubst`), `IsTriangular`, `IsStrictlyTriangular`, nilpotency `T₀ ^ n = 0`, `jacobiIterMatrix`, `jacobiApproxInv`, `inv_eq_jacobiApproxInv`, Horner/`Qin Jiushao` nested scheme, `saitBasicCore`, `saitBasic`, triangularity & invertibility preservation |
| `Papers/arxiv_2106_12836/JacobiInverse.lean` | Sections 1–2 | Summation forms (`jacobiApproxInv_eq_sum_mul`, `jacobiStep_iterate_zero_eq_sum_mulVec`) and concrete `Fin 3` witnesses over `ℚ` |
| `Papers/arxiv_2106_12836/ThresholdDropping.lean` | Sections 3, 4.1, 4.3 | `dropThreshold` (`τ ≤ ‖M i j‖`), `saitThr` (rank preservation `rank_saitThr` and `rank_saitThrCore` for `τ < 1`, collapse for `1 < τ`, exact Jacobi match for `τ ≤ 0`, finite-step stabilization `saitThr_eq_of_card_le`, M-matrix `nnz` monotonicity) |
| `Papers/arxiv_2106_12836/PatternDropping.lean` | Sections 3, 4.1 | `saitPatSet`, `saitPatCore`, `saitPat` (uniform `nnz` bound, `p = 0`/`p = 1`, exact inverse for `card ι ≤ p + 1`), `walkPattern` structural closure & non-cancellation equalities |
| `Papers/arxiv_2106_12836/DroppingStrategies.lean` | Section 3 | Re-export of `ThresholdDropping` and `PatternDropping`, concrete `Fin 3` witnesses, and cancellation counterexamples |
| `Papers/arxiv_2106_12836/DirichletLaplacian3D.lean` | Sections 4, 4.5 | 3D Dirichlet Laplacian (`10^6` system at `m = 100`, `h = 1 / 101`), discrete/continuous sine eigenpairs, Rayleigh quotients, LOBPCG Ritz interlacing, split- and left-preconditioned CG convergence |
| `Papers/arxiv_2106_12836/PreconditioningAndErrata.lean` | Sections 2–4 | `nnzRatio`, `saitRuntime`, `exists_saitRuntime_tradeoff`, `ILU(0)`–SAIT preconditioning equivalences, `L2Operator` error bounds, and counterexamples with sharp repairs for source discrepancies |

## Formalization Notes

Three presentation discrepancies in the compiled `SAIT.tex` source (`arXiv:2106.12836v2`, verified prior to `\end{document}` with `\tT` defined as `{T}_0` in `DG_macro.sty` line 6) are documented and resolved with compiling Lean counterexamples and sharp repairs:

1. **Non-commuting binomial expansion for `T^p` (`SAIT.tex:450`, Section 3)**:
   The unnumbered display writes $T^p = ((T - D) + D)^p = \sum_{i=0}^p C_p^i D^{p-i}(T - D)^i$ for a general triangular matrix $T$ with diagonal part $D$. Because $D$ and $T - D$ do not commute whenever $T$ has distinct diagonal entries, this formula fails already for a `2 × 2` upper-triangular matrix at `p = 2`, as proved in `Papers.arxiv_2106_12836.erratum_binomial_counterexample` (entry `(0, 1)` is `3` vs. `2`). The sharp repair `Papers.arxiv_2106_12836.triangular_pow_eq_binomial_of_commute` establishes the binomial expansion under the exact hypothesis `Commute T.diagPart (T - T.diagPart)` (illustrated in `Papers.arxiv_2106_12836.witness_binomial_commute_fin_two`).

2. **Entrywise support equality of `T^p` and `M_{p+1}` (`SAIT.tex:456`, Section 3)**:
   From line 450 and the shared nonzero pattern of $T - D$ and $T_0 = I - D^{-1}T$ (confirmed in `Papers.arxiv_2106_12836.supportPattern_jacobiIterMatrix_eq`), the text infers that "`T^p` has the same pattern with `M_{p+1}`" where $M_{p+1} = \sum_{i=0}^p T_0^i D^{-1}$. Even for upper-unitriangular `3 × 3` matrices ($D = I$), accidental entrywise cancellations separate `(T ^ p).supportPattern` from `(jacobiApproxInv T (p + 1)).supportPattern` (`saitPatSet T p`) in both directions: `Papers.arxiv_2106_12836.erratum_support_counterexample_left` gives `(T ^ 2) 0 2 = 3 ≠ 0` while `jacobiApproxInv T 3 0 2 = 0`, and `Papers.arxiv_2106_12836.erratum_support_counterexample_right` gives `(T ^ 2) 0 2 = 0` while `jacobiApproxInv T 3 0 2 = 3 / 2 ≠ 0` (see also `Papers.arxiv_2106_12836.witness_supportPattern_pow_ne_saitPatSet_fin_three`). The structural repair uses the Boolean walk closure `walkPattern T.supportPattern p`: both `(T ^ p).supportPattern` (`Papers.arxiv_2106_12836.supportPattern_pow_subset_walkPattern`) and `saitPatSet T p` (`Papers.arxiv_2106_12836.saitPatSet_subset_walkPattern`) are subsets of `walkPattern T.supportPattern p`, with exact equality under non-cancellation sign assumptions (`Papers.arxiv_2106_12836.supportPattern_pow_eq_walkPattern_of_nonneg` and `Papers.arxiv_2106_12836.saitPatSet_eq_walkPattern_of_nonneg`).

3. **Subscript indexing shift between Equation (2) and Equations (4)–(6) (`SAIT.tex:280` vs. `SAIT.tex:345–381`, Section 2)**:
   Equations (2) (`SAIT.tex:280`) and (3) (`SAIT.tex:300`) use 1-based term count $M_k = \sum_{i=0}^{k-1} T_0^i D^{-1}$ ($M_1 = D^{-1}$, $T^{-1} = M_n$), whereas Equations (4) (`SAIT.tex:345`), (5) (`SAIT.tex:355`), and (6) (`SAIT.tex:373`) use 0-based degree indexing $M_m = \sum_{i=0}^m T_0^i D^{-1}$ ($M_0 D = I$). `Papers.arxiv_2106_12836.erratum_index_shift_zero` records `jacobiApproxInv T 0 * T.diagPart = 0 ≠ 1` alongside `saitBasic T id 0 * T.diagPart = 1`, and `Papers.arxiv_2106_12836.saitBasic_id_eq_jacobiApproxInv` proves the exact shift `saitBasic T id m = jacobiApproxInv T (m + 1)`.
