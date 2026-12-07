# On the Sparsity Bound for the Existence of a Unique Solution in Compressive Sensing by the Gershgorin Theorem (`arXiv:2105.13198v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ljubisa Stankovic, *"On the Sparsity Bound for the Existence of a Unique Solution in Compressive Sensing by the Gershgorin Theorem"*, `arXiv:2105.13198v1` (2021).

## Formalization Notes

Statement discrepancies and formalization notes for Ljubisa Stankovic, *"On the Sparsity Bound for the Existence of a Unique Solution in Compressive Sensing by the Gershgorin Theorem"*, `arXiv:2105.13198v1` (2021).

1. **Section 7 (`Numerical Examples`, second bullet, `Coherence_gersh_T.tex`, line 253)**:
   For the `900 × 1000` Gaussian measurement matrix example, the text reads:
   *"we get `K < 16.63` as the classical limit and `K < 3.59` and `K < 4.48`, as the bounds in (17) and (18) respectively. With (16) we get `K < 4.84`."*
   Here `16.63` is a copy-paste typographical carry-over from the preceding `124 × 128` partial DFT bullet (`Coherence_gersh_T.tex`, line 251). Mathematically, for every matrix $\mathbf{A}$ and every positive integer $p$ with $\alpha_{\mathbf{A}}(p) > 0$, the global top-$p$ off-diagonal average $\alpha_{\mathbf{A}}(p)$ never exceeds the maximum off-diagonal coherence $\mu = \max_{m \ne k} \lvert \mu_{mk}\rvert$, so the classical bound $\frac{1}{2}(1 + 1/\mu)$ in Eq. (11) is always less than or equal to the global-average bound $\frac{1}{2}(1 + 1/\alpha_{\mathbf{A}})$ in Eq. (17) and can never equal `16.63` when Eq. (17) equals `3.59`.
   - **Formal verification**: `Papers.arxiv_2105_13198.globalTopAvgCoherence_le_colCoherence` and `Papers.arxiv_2105_13198.classical_bound_le_global_bound` in `Papers/arxiv_2105_13198/ImprovedBound.lean`, together with the concrete `900 × 1000` impossibility theorems `Papers.arxiv_2105_13198.not_classical_gt_global_bound`, `Papers.arxiv_2105_13198.not_section7_gaussian_bounds`, and `Papers.arxiv_2105_13198.not_section7_gaussian_bounds_approx` in `Papers/arxiv_2105_13198/BoundIncomparability.lean`.

## Source & Attribution

- **Title**: *On the Sparsity Bound for the Existence of a Unique Solution in Compressive Sensing by the Gershgorin Theorem*
- **Author(s)**: Ljubisa Stankovic
- **Copyright**: Copyright © 2021 Ljubisa Stankovic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.13198 (`arXiv:2105.13198v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, intermediate derivations, uniqueness theorems, bound comparisons, equiangular tight frame specializations, and sharpness/incomparability examples in Sections 2–6 of `arXiv:2105.13198v1` are formalized in `namespace Papers.arxiv_2105_13198` over arbitrary finite index types and `RCLike` scalar fields (`ℝ` or `ℂ`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or `sorry` declarations.

In Section 7 (`Numerical Examples`), the four empirical floating-point benchmark bullet points (evaluating specific $124 \times 128$ partial DFT/DCT, $900 \times 1000$ random Gaussian, and $N = 64$ graph Fourier transform sample realizations without specifying the omitted-row indices or random realization entries in the text) are numerical illustrations rather than theorem statements; we instead formalize explicit exact-rational underdetermined energy-normalized measurement matrices (`strictImprovementMatrix` of size $13 \times 14$ and `reverseComparisonMatrix` of size $4 \times 5$) that realize the exact strict bound separations and two-row incomparability phenomena illustrated in Sections 6–7, and we formally prove the impossibility of the typographical carry-over `K < 16.63` in the second bullet of Section 7 (recorded in `## Formalization Notes`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2105_13198/Defs.lean` | Signal sparsity (`l0Norm`, `IsSparse`, `supportFinset`), column-restricted submatrices (`submatrixCols`, `restrictSupport`), energy normalization (`IsEnergyNormalized`), pairwise and global coherence (`normPairCoherence`, `colCoherence`, `colCoherence_eq_mutualCoherence`), and row/global sorted top-$p$ off-diagonal coherence averages (`sortedRowOffDiagCoherence`, `rowTopAvgCoherence` = $\beta_{\mathbf{A}}(p)$, `globalTopAvgCoherence` = $\alpha_{\mathbf{A}}(p)$, `secondRowTopAvgCoherence` = $\gamma_{\mathbf{A}}(p)$). |
| `Papers/arxiv_2105_13198/UniquenessAndGershgorin.lean` | Known-support least-squares recovery $\mathbf{X}_K = (\mathbf{A}_K^H \mathbf{A}_K)^{-1} \mathbf{A}_K^H \mathbf{y}$ (`restrictSupport_eq_gram_inv_mulVec`), $2K$-submatrix Gramian invertibility and spark characterization (`eq_of_isSparse_of_forall_submatrixCols_gram_isUnit`, `two_mul_lt_spark_iff_forall_submatrixCols_gram_isUnit`), Gershgorin disc eigenvalue localization (`exists_submatrixCols_gram_gershgorin_bound_of_hasEigenvalue`), and the classical coherence bound $K < \frac{1}{2}(1 + 1/\mu)$ (`eq_of_isSparse_of_lt_classical_bound`). |
| `Papers/arxiv_2105_13198/ImprovedBound.lean` | Improved Gershgorin row-wise coherence criterion $(2K - 1)\beta_{\mathbf{A}}(2K - 1) < 1$ and $K < \frac{1}{2}(1 + 1/\beta_{\mathbf{A}}(2K - 1))$ (`eq_of_isSparse_of_improved_coherence_lt_one`, `eq_of_isSparse_of_lt_improved_bound`, `existsUnique_isSparse_of_lt_improved_bound`), together with the Section 6 comparison hierarchy $\frac{1}{2}(1 + 1/\mu) \le \frac{1}{2}(1 + 1/\alpha_{\mathbf{A}}(2K - 1)) \le \frac{1}{2}(1 + 1/\beta_{\mathbf{A}}(2K - 1))$ (`sparsity_bound_hierarchy`). |
| `Papers/arxiv_2105_13198/EquiangularCoincidence.lean` | Equiangular tight frame (ETF) coincidence (`etf_bounds_coincide`, `etf_bounds_coincide_of_isETF`) showing $\beta_{\mathbf{A}}(K - 1) = \gamma_{\mathbf{A}}(K) = \alpha_{\mathbf{A}}(2K - 1) = \beta_{\mathbf{A}}(2K - 1) = \mu$ and equality of all four sparsity bounds on normalized equiangular matrices and ETFs. |
| `Papers/arxiv_2105_13198/StrictImprovementWitness.lean` | Explicit $13 \times 14$ real underdetermined energy-normalized matrix `strictImprovementMatrix` on which $K = 2$ satisfies $(2K - 1)\beta_{\mathbf{A}}(3) = 12/13 < 1$ (guaranteeing unique $2$-sparse recovery) while failing both the classical coherence bound and the global top-$3$ average bound. |
| `Papers/arxiv_2105_13198/BoundIncomparability.lean` | Explicit $4 \times 5$ real underdetermined energy-normalized matrix `reverseComparisonMatrix` proving incomparability between Eq. (16) and Eq. (18) (`exists_un2_un4_incomparable`), and formal disproof of the Section 7 Gaussian-example typographical carry-over (`not_section7_gaussian_bounds`). |
