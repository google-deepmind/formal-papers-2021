# Formalization of "Entropy of Mersenne-Twisters" (`arXiv:2101.11350`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions and theorems in Fabien Le Floc'h,
*"Entropy of Mersenne-Twisters"* (`arXiv:2101.11350`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This package formalizes all analytical definitions, matrix-algebraic identities, characteristic
polynomial derivations, spectral entropy properties, and zeroland statistical moment formulas from
Sections 2–4 and Appendices A–B of `main.tex`:

- **Section 2 (Measuring entropy)**: $\mathbb{F}_2$-linear generators (`F2LinearGenerator`),
  Kolmogorov entropy $h(B) = -\sum_{|\lambda_k| < 1} \ln|\lambda_k|$ and entropy per bit,
  transpose invariance reconciling Section 2 ($B^T$) and Appendix B ($B$), Mersenne-Twister
  consecutive-word state equations (Equations (2)–(3)), MT19937 generator instantiation, and
  standard-basis recovery of transition matrices underlying Algorithms 1 and 2.
- **Section 3 (Results)**: eigenvalues of matrix powers $B^k$ over algebraically closed fields,
  Kolmogorov entropy scaling $h(B^k) = k \cdot h(B)$, unimodularity $\det(B_{\mathrm{MT19937}}) = 1$,
  equality with logarithmic Mahler measure for unimodular matrices (including MT19937), strict
  positivity $h(B_{\mathrm{MT19937}}) > 0$, specialization to $B_{\mathrm{MT19937}}^{624}$, and
  $t$-step output retention.
- **Section 4 (Reaching and escaping zeroland)**: the Hamming-weight moving average $\gamma_{n,p}$,
  deterministic bounds $0 \le \gamma_{n,p} \le 1$, exact null-hypothesis expectation $1/2$, exact
  variance $1/(4pkw)$, Chebyshev concentration bound, and an unconditional canonical i.i.d. uniform
  product-space instantiation.
- **Appendix A (Twisted GFSR characteristic polynomial)**: exact identity
  $\phi_B(t) = \phi_S(t^n - t^m)$ over any commutative ring, characteristic-$2$ reduction to
  Matsumoto–Kurita's $\phi_S(t^n + t^m)$, strict distinction between $\phi_S(t^n - t^m)$ and
  $\phi_S(t^n + t^m)$ whenever $2w \neq 0$, and $\det(B) = (-1)^{(n-1)w} \det(S)$.
- **Appendix B (Mersenne-Twister characteristic polynomial)**: companion matrix characteristic
  polynomial $\phi_A(t)$, explicit $S$-matrix block form for $w - r = 1$, general Mersenne-Twister
  characteristic polynomial formula (Equation (6)) over any commutative ring (in both filtered and
  explicit `Finset.range`/`Finset.Ico` forms), and the explicit 16-term characteristic polynomial
  and determinant $\det(B_{\mathrm{MT19937}}) = 1$ for MT19937.

**Out-of-scope empirical computations:** Numerical floating-point eigenvalue computations,
histograms and complex-plane scatter plots (Figures 1–3, Appendix E), Table 1 numerical entropy
estimates and Java OpenJDK 15 performance timings, empirical Hamming-weight plots (Figure 4), and
the hexadecimal bad-seed examples in Appendix D are numerical/experimental artifacts rather than
mathematical theorems and are not formalized.

## Module Structure

- `Papers/arxiv_2101_11350.lean`: root export module re-exporting all submodules.
- `Papers/arxiv_2101_11350/Defs.lean`: core definitions (`F2LinearGenerator`, `kolmogorovEntropy`,
  `kolmogorovEntropyPerBit`, `blockSwapPerm`, `mtSwapPerm`, `twistedGFSRMatrix`, `mtMatrixA`,
  `mtSwapMatrix`, `mtMatrixS`, `mtMatrixB`, `mt19937ParamA`, `mt19937MatrixB`,
  `hammingMovingAverage`) and semantic API lemmas.
- `Papers/arxiv_2101_11350/BlockDet.lean`: permutation signs, block-shift determinant reduction,
  companion matrix $\phi_A(t)$, rotated twist matrix $S$ for $w - r = 1$, and elimination
  polynomial recurrences.
- `Papers/arxiv_2101_11350/Charpoly.lean`: twisted GFSR characteristic polynomial (Appendix A),
  general Mersenne-Twister characteristic polynomial (Appendix B), and MT19937 characteristic
  polynomial and determinant.
- `Papers/arxiv_2101_11350/Entropy.lean`: matrix-power eigenvalues, Kolmogorov entropy properties
  and Mahler-measure identity, strict positivity for MT19937, Mersenne-Twister state shift and
  output retention, MT19937 `F2LinearGenerator` instantiation, and standard-basis matrix recovery.
- `Papers/arxiv_2101_11350/Zeroland.lean`: Hamming weight identities, deterministic bounds,
  null-hypothesis expectation $1/2$, variance $1/(4pkw)$, Chebyshev inequality, and canonical
  product-measure instantiation.

## Statement Map

| Paper location (`main.tex`) | Mathematical result | Lean declaration (`Papers.arxiv_2101_11350.*`) |
| :--- | :--- | :--- |
| Sec. 2, Eq. (1) (`main.tex:76-78`) | Kolmogorov entropy $h = -\sum_{\lvert\lambda_k\rvert < 1} \ln\lvert\lambda_k\rvert$ | `kolmogorovEntropy`, `kolmogorovEntropy_eq_neg_sum_filter`, `kolmogorovEntropyPerBit` |
| Sec. 2 (`main.tex:85-95`) | $\mathbb{F}_2$-linear generator recurrence & MT19937 instance | `F2LinearGenerator`, `F2LinearGenerator.stateSeq`, `F2LinearGenerator.outputSeq`, `mt19937Generator` |
| Sec. 2, Eq. (2)–(3) (`main.tex:99-132`) | MT consecutive-word shift & leading-word update | `mtMatrixB_vecMul_shift`, `mtMatrixB_vecMul_head`, `mt19937Generator_stateSeq_succ` |
| Sec. 2 (`main.tex:103, 407`) | Transpose invariance $h(B^T) = h(B)$ | `kolmogorovEntropy_transpose` |
| Sec. 2, Alg. 1–2 (`main.tex:139-169, 478-504`) | Standard-basis recovery of transition matrix rows/columns | `F2LinearGenerator.stateSeq_one_single`, `recover_matrix_row_from_basis` |
| Sec. 3 (`main.tex:200`) | Unimodularity, Mahler measure & strict positivity for MT19937 | `det_mt19937`, `kolmogorovEntropy_eq_logMahlerMeasure`, `kolmogorovEntropy_mt19937_eq_logMahlerMeasure`, `kolmogorovEntropy_mt19937_pos` |
| Sec. 3 (`main.tex:215`, Fig. 2) | Eigenvalues & entropy of $B^k$, $h(B^{624}) = 624\,h(B)$, output retention | `roots_charpoly_pow`, `mem_spectrum_pow_iff`, `kolmogorovEntropy_pow`, `kolmogorovEntropy_mt19937_pow_624`, `mtMatrixB_vecMul_pow_shift`, `mtMatrixB_vecMul_pow_retains_outputs` |
| Sec. 4, Eq. (4) (`main.tex:261-264`) | Zeroland moving average $\gamma_{n,p}$, bounds, mean $1/2$, variance $1/(4pkw)$ | `hammingMovingAverage`, `hammingMovingAverage_nonneg`, `hammingMovingAverage_le_one`, `integral_hammingMovingAverage_eq_half`, `variance_hammingMovingAverage_eq`, `chebyshev_hammingMovingAverage` |
| Sec. 4 (`main.tex:264`) | Unconditional i.i.d. uniform product-space instantiation | `fairBoolMeasure`, `uniformWindowMeasure`, `uniformWindowOutputs`, `integral_hammingMovingAverage_uniform_eq_half`, `variance_hammingMovingAverage_uniform_eq` |
| App. A (`main.tex:327-330`) | Twisted GFSR charpoly $\phi_B(t) = \phi_S(t^n - t^m)$, char-$2$ reduction & non-equality over $\mathbb{Z}$ | `charpoly_twistedGFSRMatrix`, `charpoly_twistedGFSRMatrix_charTwo`, `charpoly_twistedGFSRMatrix_ne_add`, `det_twistedGFSRMatrix` |
| App. B (`main.tex:433`) | Companion matrix charpoly $\phi_A(t) = t^w - \sum_{i=0}^{w-1} a_i t^{w-i-1}$ | `charpoly_mtMatrixA` |
| App. B (`main.tex:435-444`) | Explicit $S$ matrix when $w - r = 1$ | `mtMatrixS_eq_of_sub_eq_one` |
| App. B, Eq. (6) (`main.tex:464-466`) | General Mersenne-Twister charpoly $\phi_B(t)$ | `charpoly_mtMatrixB`, `charpoly_mtMatrixB_range` |
| App. B (`main.tex:467-474`) | Explicit 16-term MT19937 charpoly & $\det(B_{\mathrm{MT19937}}) = 1$ | `charpoly_mt19937`, `det_mt19937` |

## Source & Attribution

- **Title**: *Entropy of Mersenne-Twisters*
- **Author(s)**: Fabien Le Floc'h
- **Copyright**: Copyright (c) 2020–2021 Fabien Le Floc'h (`\copyrightyear{2020}`)
- **Source**: https://arxiv.org/abs/2101.11350 (`arXiv:2101.11350v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
