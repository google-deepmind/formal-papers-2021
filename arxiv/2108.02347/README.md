# Formalization of FMMformer (`arXiv:2108.02347v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line and label references below refer to the compiled source `main.tex`
of `arXiv:2108.02347v1`. Every discrepancy documented here is backed by a compiling genuine-carrier
counterexample on the flagship inverse-square kernel `inverseSquareKernel` (`g(s) = 1 / s^2`) in
`Papers/arxiv_2108_02347/MultipoleApprox.lean`.

1. **Exact rank equality `rank = p` for arbitrary small `ε > 0` (`Lemma 1`, `main.tex:331-336`)**
   - *Source statement*: Lemma 1 asserts that for any `ε > 0`, there exist *rank `p`* matrices
     `U ∈ ℝ^{|T₁| × p}` and `V ∈ ℝ^{|T₂| × p}` with `p ≥ C |log_δ ε|` approximating the submatrix
     `A(T₁, T₂)` within `ε`.
   - *Discrepancy*: A matrix `U ∈ ℝ^{|T₁| × p}` cannot have exact rank `p` once `p > |T₁|` (nor can
     `U Vᵀ` exceed `min(|T₁|, |T₂|)` in rank), which necessarily occurs for small `ε > 0` when
     `p ≥ C |log_δ ε|`. Moreover, the intended complexity statement is an upper bound `rank ≤ p` with
     `p ≤ C (|log_δ ε| + 1)^e` rather than an unboundedly large exact rank `p ≥ C |log_δ ε|`.
   - *Counterexample*: `Papers.arxiv_2108_02347.not_exists_exact_rank_eq_of_small_eps` in
     `Papers/arxiv_2108_02347/MultipoleApprox.lean` exhibits a concrete `1/2`-well-separated partition
     with `|T₁| = 1`, `|T₂| = 1` where for every `C > 0` there exists `ε > 0` admitting no `p ≥ C |log_{1/2} ε|`
     and `U ∈ ℝ^{|T₁| × p}` of exact rank `p`.
   - *Formalized repair*: The formalization proves `rank(U Vᵀ) ≤ p` with an upper rank bound
     `p ≤ C (|log_δ ε| + 1)` in `d = 1` (`exists_lowRank_approx_scalar_relative`,
     `exists_lowRank_approx_scalar_entrywise_rel`,
     `AreWellSeparated.exists_lowRank_approx_scalar_entrywise_rel`) and
     `p ≤ C (|log_δ ε| + 1)^(d + 2)` in general dimension `d` (`exists_lowRank_approx_center_rel`,
     `exists_lowRank_approx_entrywise_rel`, `AreWellSeparated.exists_lowRank_approx_entrywise_rel`).

2. **Relative vs. unnormalized entrywise absolute error in Lemma 1 (`Lemma 1`, `main.tex:332-335`)**
   - *Source statement*: The prose of Lemma 1 mentions "relative tolerance `ε > 0`" while the display
     inequality writes `|A(i, j) - (U Vᵀ)(i, j)| ≤ ε` with no scaling by `|A(i, j)|`, `|g ‖q_i - k^*‖|`,
     or lower bound on `‖q_i - k^*‖`.
   - *Discrepancy*: Because assumptions `(A1)`–`(A3)` and well-separation are scale-covariant while
     singular kernels such as `g(s) = 1 / s^2` blow up as `s → 0+`, no fixed rank budget `p ≤ 1` (or
     fixed `(C, ε)`) can achieve a scale-uniform *unnormalized* entrywise bound `|A(i, j) - (U Vᵀ)(i, j)| ≤ B`
     independent of the spatial scale `‖q_i - k^*‖`.
   - *Counterexample*: `Papers.arxiv_2108_02347.not_exists_scale_uniform_abs_rank_one` proves on a
     `2 × 2` well-separated configuration for `inverseSquareKernel` (`δ = 1 / 2`) that for every `B : ℝ`
     there exist `1/2`-well-separated query/key points for which every rank-`≤ 1` approximation has
     entrywise error strictly exceeding `B`.
   - *Formalized repair*: Unconditional `N`- and scale-uniform rank bounds are proved for both the
     center-relative error `ε |g ‖q_i - k^*‖|` (`exists_lowRank_approx_center_rel`) and the entrywise
     relative error `ε |A(i, j)|` (`exists_lowRank_approx_entrywise_rel`,
     `AreWellSeparated.exists_lowRank_approx_entrywise_rel`), as well as the scale-free relative
     numerical `ε`-rank `relativeNumericalRank ε A(T₁, T₂)` (`relativeNumericalRank_indexBlockSubmatrix_le`,
     `relativeNumericalRank_indexBlockSubmatrix_scalar_le`,
     `AreWellSeparated.exists_relativeNumericalRank_indexBlockSubmatrix_le`), while the unnormalized
     bound `≤ ε` is proved under an explicit uniform magnitude bound `|g ‖q_i - k^*‖| ≤ M_bound`
     (`exists_lowRank_approx_abs_of_bound`) or for fixed configurations (`AreWellSeparated.exists_lowRank_approx_abs`).

3. **Sign and modulus errors in the Appendix A 1D proof (`main.tex:1179-1189`)**
   - *Source statement*: Appendix A defines `r = (k_j - k^*) / |q_i - k^*|`, writes
     `|q_i - k_j| = |q_i - k^*| (1 + r)`, and sets
     `b_m(k_j - k^*) = (g^{(m)}(1) / m!) |k_j - k^*|^m`.
   - *Discrepancy*: Both `|q_i - k_j| = |q_i - k^*| (1 + r)` and the unsigned Taylor factor
     `|k_j - k^*|^m` fail whenever `q_i - k^*` and `k_j - k^*` have the same sign: subtracting `k_j`
     shrinks the distance when `k_j - k^*` and `q_i - k^*` point in the same direction and increases it
     when they point in opposite directions, so the expansion must depend on the signed ratio
     `-(k_j - k^*) / (q_i - k^*)` rather than `|k_j - k^*|`.
   - *Counterexample*: `Papers.arxiv_2108_02347.literalAppendixA_sign_and_abs_counterexample` exhibits a
     `1/2`-well-separated triple `q_0 = 2`, `k_1 = 1/2`, `k_2 = -1/2`, `k^* = 0` under
     `inverseSquareKernel` (`g(s) = 1 / s^2`) where the `+r` identity fails at `(0, 1)` and where the
     literal unsigned generators `literalAppendixAU` and `literalAppendixAV` coincide on both columns
     while the true kernel entries are `4/9` and `4/25`, forcing approximation error at least `32 / 225`
     for *every* truncation order `p : ℕ`.
   - *Formalized repair*: `scalar_wellSeparated_factorization`, `scalarMultipoleU`, `scalarMultipoleV`,
     and `scalarMultipole_geometric_error` use the signed ratio `-(k_j - k^*) / (q_i - k^*)`, i.e.,
     `(q_i - k^*)^{-m}` paired with `(-1)^m (g^{(m)}(1) / m!) (k_j - k^*)^m`.

4. **Explicit `N ≥ 3` condition for feature-map linear independence (`main.tex:443-452`)**
   - *Source statement*: Section 3.2.1 asserts that `φ₁(x), φ₂(x), φ₃(x)` are linearly independent
     for almost all `x ∈ ℝ^N`, leaving implicit the sequence-length requirement `r ≪ N` from
     Proposition 1 (`r = 3`).
   - *Discrepancy*: Three vectors in `ℝ^N` cannot be linearly independent when `N < 3`.
   - *Counterexample*: `Papers.arxiv_2108_02347.not_linearIndependent_fmmFeatureFamily_of_lt_three` in
     `Papers/arxiv_2108_02347/KernelAttention.lean` proves linear dependence for every `x ∈ ℝ^N` when
     `N < 3`.
   - *Formalized repair*: `ae_linearIndependent_fmmFeatureFamily` and
     `ae_rank_multiKernelMatrix_fmmFeatureFamily` explicitly require the sharp hypothesis `3 ≤ N`.

5. **General-dimension polynomial exponent `d + 2` and spectral norm factor (`main.tex:331-336, 361`)**
   - In `d = 1`, the formalization achieves the optimal linear rank bound `p ≤ C (|log_δ ε| + 1)`. In
     general dimension `d`, `exists_lowRank_approx_center_rel` and `exists_lowRank_approx_entrywise_rel`
     prove the `N`-uniform polylogarithmic bound `p ≤ C (|log_δ ε| + 1)^(d + 2)` via Chebyshev–radial
     and multinomial expansion (rather than the tighter classical `O(|log_δ ε|^(d - 1))` spherical-harmonic
     dimension count). Similarly, `relativeNumericalRank_indexBlockSubmatrix_le` and
     `numericalRank_indexBlockSubmatrix_le_of_bound` convert entrywise bounds to spectral `‖·‖₂` bounds
     via `‖E‖₂ ≤ √(|T₁| |T₂|) ‖E‖_∞`, placing `√(|T₁| |T₂|) + 1` inside the logarithm.

## Source & Attribution

- **Title**: *FMMformer: Efficient and Flexible Transformer via Decomposed Near-field and Far-field Attention*
- **Author(s)**: Tan M. Nguyen, Vai Suliafu, Stanley J. Osher, Long Chen, Bao Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2108.02347 (`arXiv:2108.02347v1`); arXiv cs.LG (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalized results compile under standard Lean axioms (`propext`, `Classical.choice`, and
`Quot.sound`) with zero `sorry`s and zero external axioms. All declarations in `Papers/arxiv_2108_02347/`
reside strictly inside `namespace Papers.arxiv_2108_02347`.

**Scope covered**: Every mathematical definition, construction, lemma, proposition, and proof in
Sections 1–3 and Appendices A–C of `main.tex` (`arXiv:2108.02347v1`),
including:
- Scaled dot-product attention (`softmaxAttention`, `softmaxAttentionVec`) and near-field plus
  far-field decomposed and sigmoid-blended attention (`decomposedAttention`, `blendedAttention`,
  `sigmoidBlendedAttention`).
- Distance-kernel assumptions `(A1)`–`(A3)`, power-law classification of smooth positive-ray
  multiplicative kernels, and the flagship inverse-square kernel `inverseSquareKernel`.
- Well-separated index sets (`IsWellSeparatedWith`, `AreWellSeparated`), the center-collapse
  dichotomy, explicit 3D partition witnesses, repaired 1D Appendix A Taylor multipole approximations,
  general `d`-dimensional multipole low-rank bounds via Chebyshev/multinomial separation, and
  both absolute `Matrix.numericalRank` and scale-free `relativeNumericalRank` bounds.
- `(p, q)`-semiseparable and diagonal-plus-`(p, q)`-semiseparable matrices (Bebendorf Definition 1.10)
  in `PaperLib.NumericalAnalysis.LinearAlgebra.Semiseparable`, together with off-band rank bounds
  for banded-plus-outer-sum attention matrices.
- Banded near-field softmax attention (`nearFieldBandedAttentionMatrix`), row-stochasticity, diagonal
  and full-attention limits, and `(2k + 1) N` support bounds.
- Rank-`r` outer-product regrouping, inner-product kernel linearization, multi-kernel far-field
  attention matrices, causal prefix masking, exact rank `r` characterization of `multiKernelMatrix`
  (Proposition 1 / Appendix B), and `elu`/`tanh` regularity plus Lebesgue almost-everywhere linear
  independence of `(φ₁, φ₂, φ₃)` for `N ≥ 3`.

**Non-theorem empirical content**: Experimental benchmarks (synthetic copy task, Long Range Arena,
WikiText-103 perplexity tables, GPU timing/memory plots, and training visualizations in Section 4
and Appendices D–F) are empirical evaluations rather than mathematical theorems and are excluded from
formalization.

See `## Formalization Notes` for statement discrepancies and formalization notes on Lemma 1 and its
Appendix A proof in `arXiv:2108.02347v1`.

## Module Map

- [`Papers/arxiv_2108_02347/Defs.lean`](Papers/arxiv_2108_02347/Defs.lean): attention operators, kernel assumptions `(A1)`–`(A3)`,
  well-separation predicates, `relativeNumericalRank`, banded near-field operators, kernelized
  far-field operators, and feature maps.
- [`Papers/arxiv_2108_02347/MultipoleApprox.lean`](Papers/arxiv_2108_02347/MultipoleApprox.lean): smooth multiplicative
  kernel classification, well-separation dichotomy, repaired 1D and general `d`-dimensional multipole
  approximation bounds, and genuine-carrier counterexamples.
- [`Papers/arxiv_2108_02347/NumericalRankBounds.lean`](Papers/arxiv_2108_02347/NumericalRankBounds.lean):
  absolute `Matrix.numericalRank` and scale-free `relativeNumericalRank` bounds on well-separated
  kernel blocks, plus semiseparable and off-band rank bounds.
- [`Papers/arxiv_2108_02347/KernelAttention.lean`](Papers/arxiv_2108_02347/KernelAttention.lean): banded near-field softmax
  properties, rank-`r` regrouping, kernel linearization, causal prefix masking, multi-kernel rank
  characterization, and Lebesgue almost-everywhere linear independence of `(φ₁, φ₂, φ₃)`.
- [`PaperLib/NumericalAnalysis/LinearAlgebra/Semiseparable.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/Semiseparable.lean):
  paper-independent theory of `Matrix.upperTriPart`, `Matrix.lowerTriPart`, `Matrix.IsSemiseparable`,
  and `Matrix.IsDiagPlusSemiseparable` over commutative semirings and strong-rank rings.
