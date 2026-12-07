# Data Discovery Using Lossless Compression-Based Sparse Representation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, derivations, and results of `arXiv:2103.08765v2`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Paper**: *Data Discovery Using Lossless Compression-Based Sparse Representation*
- **Authors**: Elyas Sabeti, Peter X. K. Song, Alfred O. Hero III
- **Version**: `arXiv:2103.08765v2`

To make all definitions and theorems completely explicit in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the formalization records the following clarifications and modeling choices relative to the preprint:

1. **Rissanen's iterated logarithm $\log^*$ (Section 2.1, Equation (3))**: The paper describes $\log^*(x) = \log_2 x + \log_2 \log_2 x + \cdots$ as continuing while the argument to the logarithm is positive. Following Rissanen's standard convention of summing positive terms, `logStar` sums $\log_2$ iterates while $x > 1$ (since $\log_2 x \le 0$ for $0 < x \le 1$).
2. **Domain, residual, bound, and uniqueness conditions in Theorem 1 (Section 2.2)**:
   - *Non-empty admissible sparsity range*: The optimization range $1 \le k < l / 2$ (`admissibleSparsitySet l`) is non-empty if and only if $l \ge 3$ (so $N \ge 2$ for dyadic lengths $l = 2^N$, excluding the trivial lengths $l = 1$ and $l = 2$). Theorem 1's optimality results explicitly assume `admissibleSparsitySet l` is non-empty.
   - *Nonzero residual energy*: Splitting $\log_2\!\left(\frac{2\pi}{l}\|\nabla^{(l-k)}\mathbf{W}\mathbf{x}\|^2\right)$ into $\log_2\frac{2\pi}{l} + \log_2\|\nabla^{(l-k)}\mathbf{W}\mathbf{x}\|^2$ and ensuring positive MLE variance $\widehat{\sigma}^2 > 0$ requires $\nabla^{(l-k)}\mathbf{W}\mathbf{x} \neq 0$ (`keepSmallest (l - k) (waveletCoeffs W x) ≠ 0`). This non-degeneracy hypothesis is stated explicitly in the splitting and MLE optimality lemmas.
   - *Cover–Thomas surrogate vs. exact combinatorial codelength*: The proof of Theorem 1 replaces $\log_2 \binom{l}{k}$ with Cover and Thomas's upper bound $l H(k/l) + \frac{1}{2}\log_2 l + \log_2\frac{\pi}{8}$, which is generally a strict inequality (e.g., at $l = 8, k = 2$). The formalization distinguishes the surrogate codelength `totalSparseMDLCodelength` (for which the objective-plus-constant identity holds with equality in `totalSparseMDLCodelength_eq_objective_add_constant`) from the exact combinatorial codelength `exactTotalSparseMDLCodelength` (which satisfies the upper bounds `exactTotalSparseMDLCodelength_le_objective_add_constant` and `inf_exactTotalSparseMDLCodelength_le_optimalSparseCodelength`).
   - *Non-uniqueness of $\arg\min k$ and magnitude tie-breaking*: For general signals with $l \ge 8$, the discrete objective over $1 \le k < l/2$ can attain its minimum at more than one sparsity level $k$, and equal-magnitude wavelet coefficients can tie under $\triangle^{(k)}$ / $\nabla^{(k)}$. The formalization resolves magnitude ties deterministically by index order (`magStrictLt` / `magRank`) and expresses Theorem 1 via the minimizer predicate `IsOptimalSparsity` together with a selected minimizer `optimalSparsityK`.
3. **Atypicality detection criterion and typical codelength (Section 3.1)**:
   - *Sign convention between $L_a < L_t$ and $L'_a - L_t > \tau$*: Section 3.1 defines an atypical sequence in prose as one coded with fewer bits by the atypical encoder than by the typical encoder ($L_a < L_t$, equivalently $L_t - L'_a > \tau$ since $L'_a = L_a - \tau$), whereas the displayed detection criterion writes $L'_a - L_t > \tau$ (equivalently $L_a - L_t > 2\tau$). For $\tau \ge 0$, these two inequalities are mutually exclusive. To remain faithful to both the displayed formula and the prose definition, the formalization provides both predicates: `IsDetectedAnomaly` for the literal inequality $L'_a - L_t > \tau$ and `IsShorterAtypicalCode` for the shorter-codelength criterion $L_a < L_t$ (with their equivalences `isDetectedAnomaly_iff_atypicalCodelength` and `isShorterAtypicalCode_iff_reducedAtypicalCodelength`).
   - *Non-empty dictionary and parameter count in $L_t$*: The typical codelength `typicalCodelength` requires a non-empty training dictionary $\mathcal{D}$ so that the minimum over $d \in \mathcal{D}$ is well-defined, and follows the paper's displayed formula for $L_t$ verbatim (whose parameter-complexity term $\frac{5}{2}k_d + \frac{k_d}{2}\log_2 l$ depends only on $k_d$ without an extra $+1$ noise-variance parameter term).

## Source & Attribution

- **Title**: *Data Discovery Using Lossless Compression-Based Sparse Representation*
- **Author(s)**: Elyas Sabeti, Peter X. K. Song, Alfred O. Hero III
- **Copyright**: Copyright © 2021 Elyas Sabeti, Peter X. K. Song, Alfred O. Hero III (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.08765 (`arXiv:2103.08765v2`); arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable mathematical definition, equation, derivation, theorem, and analytic conclusion
in `arXiv:2103.08765v2` is proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms or imported megatheorems:

- **Section 2 (Equation (1))**: Orthonormal Discrete Wavelet
  Transform (DWT) matrices $\mathbf{W} \in \mathrm{O}(l, \mathbb{R})$ on Euclidean signal spaces
  $\mathbb{R}^l$ (`EuclideanSpace ℝ (Fin l)`), dyadic block lengths $l = 2^N$, wavelet expansion
  coefficients $\boldsymbol{\alpha} = \mathbf{W}\mathbf{x}$, reconstruction
  $\mathbf{W}^T\boldsymbol{\alpha}$, Parseval norm preservation, the $\ell_0$ sparsity count
  $\|\boldsymbol{\alpha}\|_0 = k$, the additive Gaussian white-noise sparse model
  $\mathbf{x} = \mathbf{W}^T\boldsymbol{\alpha}^{(k)} + \mathbf{n}$, and the lossless full-basis
  reconstruction case $k = l$.
- **Section 2.1 (Equations (2)–(3))**:
  Rissanen's iterated base-$2$ logarithm $\log^*(l) = \log_2 l + \log_2\log_2 l + \cdots$ and the
  three-part Minimum Description Length (MDL) decomposition
  $L(\mathbf{x}, \boldsymbol{\theta}_m, m) = L(m) + L(\boldsymbol{\theta}_m \mid m) +
  L(\mathbf{x} \mid \boldsymbol{\theta}_m, m)$ with bounded and unbounded model-index priors,
  parameter-independent and parameter-dependent real parameter codelengths, and negative base-$2$
  log-likelihood data codelengths.
- **Section 2.2 (Theorem 1, Figure 1)**:
  Magnitude-thresholding operators $\triangle^{(k)}$ (keeping the $k$ largest-magnitude components)
  and $\nabla^{(k)}$ (keeping the $k$ smallest-magnitude components), their orthogonal
  complementary decomposition $\triangle^{(k)}(\mathbf{y}) + \nabla^{(l-k)}(\mathbf{y}) =
  \mathbf{y}$, best $k$-sparse approximation optimality, joint maximum likelihood estimation of
  $(\boldsymbol{\widehat{\alpha}}^{(k)}, \widehat{\sigma}^2)$, Cover and Thomas's upper bound
  $\log_2 \binom{l}{k} \le l H(k/l) + \frac{1}{2}\log_2 l + \log_2 \frac{\pi}{8}$, Theorem 1
  characterizing the optimal sparsity $k^*$ and minimum lossless description length $L$ over
  $1 \le k < l / 2$, and the two post-theorem conclusions (strict monotonicity of complexity
  codelength vs. monotonic decrease of error codelength on $1 \le k \le l / 2$, and vanishing
  residual energy at $k = l$).
- **Section 3 & Section 3.1 (Figures 2–3, Table 1)**: AIC and BIC
  sparse model selection objectives, normalized sparsity ratio $k / l$, after-to-before inoculation
  standard-deviation ratio, training-dictionary typical codelength $L_t$, atypical codelengths
  $L_a = L + \log_2 l + \tau$ and $L'_a = L_a - \tau = L + \log_2 l$, anomaly detection criteria
  $L'_a - L_t > \tau$ and $L_a < L_t$, and concrete non-degenerate intended-domain dyadic
  orthonormal wavelet witnesses.

Empirical plots and experimental numerical summaries on the human viral challenge wearable dataset
in Section 3 (Figures 1–3 and the empirical entries of Table 1) are experimental evaluations of the
formalized mathematical estimators and criteria.

## Module Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 & Section 2.1 (Equations (1)–(3)) | `Papers/arxiv_2103_08765/SparseModel.lean` | `IsDyadicLength`, `waveletCoeffs`, `waveletRecon`, `l0Norm`, `IsSparseDecomposition`, `gaussianSparseLikelihood`, `gaussianNegLogLikelihood`, `binaryEntropyBits`, `logStar`, `generalMDLCodelength`, `modelIndexCodelength`, `paramCodelengthIndep`, `paramCodelengthDep`, `paramCodelength`, `dataCodelength`, `keepSmallest`, `keepLargest`, `admissibleSparsitySet`, `sparseMDLObjective`, `sparseMDLConstant`, `optimalSparseCodelength` |
| Section 2.2 (Theorem 1, Figure 1) | `Papers/arxiv_2103_08765/OptimalSparseMDL.lean` | `keepLargest_add_keepSmallest`, `norm_keepSmallest_sub_sq_le_norm_sub_sq`, `mleWaveletCoeffs`, `mleNoiseVar`, `mleNoiseVar_eq_keepSmallest_norm_sq`, `gaussianNegLogLikelihood_mle_eq`, `gaussianNegLogLikelihood_mle_le`, `log2_choose_le_cover_thomas`, `totalSparseMDLCodelength_eq_objective_add_constant`, `exactTotalSparseMDLCodelength_le_objective_add_constant`, `IsOptimalSparsity`, `optimalSparsityK`, `optimalSparseCodelength_eq_inf_totalSparseMDLCodelength`, `inf_exactTotalSparseMDLCodelength_le_optimalSparseCodelength`, `complexityCodelength_strictMono`, `errorCodelength_anti`, `norm_keepSmallest_sub_self_eq_zero`, `tendsto_log2_residual_atBot` |
| Section 3 & Section 3.1 (Figures 2–3, Table 1) | `Papers/arxiv_2103_08765/Atypicality.lean` | `aicSparseObjective`, `bicSparseObjective`, `bicSparseObjective_sub_aicSparseObjective`, `sparsityRatio`, `stdDevRatio`, `DictionaryEntry`, `typicalEntryObjective`, `typicalCodelength`, `atypicalCodelength`, `reducedAtypicalCodelength`, `atypicalCodelength_eq_optimalSparseCodelength_add`, `reducedAtypicalCodelength_eq_optimalSparseCodelength_add`, `IsDetectedAnomaly`, `IsShorterAtypicalCode`, `exists_intended_domain_dyadic_sparse_mdl_witness` |
