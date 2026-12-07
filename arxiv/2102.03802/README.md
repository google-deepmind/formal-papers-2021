# Dimension Free Generalization Bounds for Non Linear Metric Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **Mark Kozdoba** and **Shie Mannor**,
*Dimension Free Generalization Bounds for Non Linear Metric Learning* (`arXiv:2102.03802v1`),
inside `namespace Papers.arxiv_2102_03802` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Statement and proof discrepancies identified during the Lean 4 formalization of Mark Kozdoba and
Shie Mannor, *Dimension Free Generalization Bounds for Non Linear Metric Learning*
(`arXiv:2102.03802v1`, latest version on arXiv), together with verified counterexamples on genuine
carriers under standard Lean axioms.

### 1. Missing Factor of $4$ in the Section 3 Linear Metric-Learning Baseline (`main.tex`, Section 3, lines 220–223)

- **Source location**: `arXiv:2102.03802v1`, `main.tex`, Section 3 (``),
  Equation ``, lines 220–223.
- **Note**: For linear embeddings $\phi = \mathrm{id}$ ($f^*_A(x) = A^{\mathsf{T}} x$) on
  sample pairs satisfying $\|x_i\|_2 \le b$ and $\|x'_i\|_2 \le b$, Equation ``
  displays
  $\mathfrak{R}(\mathcal{F}_{X, X', k}(\mathcal{G})) \le
  \frac{b^2 \sup_{A \in \mathcal{G}} \|A A^{\mathsf{T}}\|_F}{k \sqrt{n}}$. Because the rank-one
  outer products in the Rademacher sum involve the differences $u_i = x_i - x'_i$ with
  $\|u_i\|_2 \le \|x_i\|_2 + \|x'_i\|_2 \le 2 b$ and $\|u_i u_i^{\mathsf{T}}\|_F = \|u_i\|_2^2 \le
  4 b^2$, the uncentered bound requires a numerical factor of $4$. At $n = d = k = 2$, $b = 1$,
  $M = 1$ with $X = I_2$, $X' = -I_2$, and $\mathcal{G} = \{0, E_{00}, E_{10}\} \subseteq
  \mathbb{R}^{2 \times 2}$, every row has Euclidean norm $1$ and every $A \in \mathcal{G}$
  satisfies $\|A A^{\mathsf{T}}\|_F \le 1$, yet
  $\mathfrak{R}(\mathcal{F}_{X, X', 2}(\mathcal{G})) = 3/4 > \frac{1}{2\sqrt{2}}$.
- **Lean counterexample**: `Papers.arxiv_2102_03802.counterexample_linear_bound_const_one` in
  `Papers/arxiv_2102_03802/Errata.lean`.
- **Formalized statement**: `Papers.arxiv_2102_03802.rademacherComplexity_linear_le_frobenius_mul_transpose`
  in `Papers/arxiv_2102_03802/DudleySparseBound.lean` proves the sharp bound
  $\mathfrak{R}(\mathcal{F}_{X, X', k}(\mathcal{G})) \le
  \frac{4 b^2 M}{k \sqrt{n}}$ whenever $\|A A^{\mathsf{T}}\|_F \le M$ for all $A \in \mathcal{G}$.

### 2. Missing Factor of $4$ in the Coordinatewise Squared-Difference Bound (`main.tex`, Section 4.2, line 386)

- **Source location**: `arXiv:2102.03802v1`, `main.tex`, Section 4.2 (``),
  proof of Lemma 5 (``), line 386.
- **Note**: For $A \in \mathcal{G}_a^k$, $\|x_i\|_2, \|x'_i\|_2 \le b$, $\phi(0) = 0$, and
  $L$-Lipschitz $\phi$, the proof sets
  $r_j = (\phi(A^{\mathsf{T}} x_i)_j - \phi(A^{\mathsf{T}} x'_i)_j)^2$ and states that
  $\phi(\langle A_{\cdot j}, x_i \rangle) \le a b \|\phi\|_{\mathrm{Lip}}$ implies
  $\|r\|_\infty \le a^2 b^2 \|\phi\|_{\mathrm{Lip}}^2$. Because
  $|\phi(\langle A_{\cdot j}, x_i \rangle) - \phi(\langle A_{\cdot j}, x'_i \rangle)| \le
  |\phi(\langle A_{\cdot j}, x_i \rangle)| + |\phi(\langle A_{\cdot j}, x'_i \rangle)| \le
  2 a b \|\phi\|_{\mathrm{Lip}}$, squaring introduces a factor of $4$, so the sharp bound is
  $\|r\|_\infty \le 4 a^2 b^2 \|\phi\|_{\mathrm{Lip}}^2$ (consistent with Remark
  ``, `main.tex` line 440).
- **Lean counterexample**: `Papers.arxiv_2102_03802.counterexample_lemma5_r_bound` in
  `Papers/arxiv_2102_03802/Errata.lean` (at $d = 1, k = 1, n = 1, a = b = L = 1$, $\phi = \mathrm{id}$,
  $A = (1) \in \mathcal{G}_1^1$, $x_0 = 1$, $x'_0 = -1$, giving $r_0 = 4 > 1$).
- **Formalized statement**: `Papers.arxiv_2102_03802.inducedDistance_le_of_mem_boundedAmplificationBall`
  in `Papers/arxiv_2102_03802/Basic.lean` proves $0 \le \rho_{k, f^*_A}(x, x') \le 4 a^2 b^2 L^2$.

### 3. Coordinate-Restriction Concentration Exponent and Threshold (`main.tex`, Section 4.2, lines 389 and 394–400)

- **Source location**: `arXiv:2102.03802v1`, `main.tex`, Section 4.2 (``),
  proof of Lemma 5 (``), lines 389 and 394–400 (Equation
  ``).
- **Note**: Substituting the understated bound $\|r\|_\infty \le a^2 b^2 \|\phi\|_{\mathrm{Lip}}^2$
  into concentration over uniform coordinate selections $\pi : \{1, \dots, l\} \to \{1, \dots, k\}$
  leads lines 389 and 394 to state
  $\mathbb{P}_\pi(|\hat{r} - \bar{r}| > t) \le 2 \exp(-l t^2 / (a b \|\phi\|_{\mathrm{Lip}})^4)$
  and lines 396–400 to conclude that there exists a coordinate restriction $A \pi \in \mathcal{G}_a^l$
  satisfying $\max_{i \le n} |f_A(i) - f_{A \pi}(i)| \le
  (a b \|\phi\|_{\mathrm{Lip}})^2 \sqrt{\log(4n)} / \sqrt{l}$. At $d = 1, k = 2, l = 1, n = 1,
  a = b = L = 1$ with $\phi = \mathrm{id}$, $A = (1, 0) \in \mathcal{G}_1^2$, $x_0 = 1$, and
  $x'_0 = -1$, we have $r = (4, 0)$ and $\bar{r} = 2$, so every $1$-column restriction
  `colRestriction A π` yields $\hat{r} \in \{4, 0\}$ and $|f_A(0) - f_{A \pi}(0)| = 2 >
  \sqrt{\log 4}$, while at $t = 3/2$ the deviation probability equals $1 > 2 \exp(-9/4)$.
- **Lean counterexample**: `Papers.arxiv_2102_03802.counterexample_lemma5_coordRestriction` in
  `Papers/arxiv_2102_03802/Errata.lean`.
- **Formalized statement**: Using Hoeffding's inequality on $[0, 4 a^2 b^2 L^2]$,
  `Papers.arxiv_2102_03802.exists_coordRestriction_sampleDistance_dist_le` and
  `Papers.arxiv_2102_03802.exists_approx_boundedAmplification_sampleDistance_le` in
  `Papers/arxiv_2102_03802/DimensionReduction.lean` establish the coordinate-restriction
  approximation bound with constant $2\sqrt{2}$, namely
  $\max_{i \le n} |f_A(i) - f_{A \pi}(i)| \le
  2\sqrt{2} \, a^2 b^2 L^2 \sqrt{\log(4n)} / \sqrt{l}$, which leaves the asymptotic $O(n^{-1/4})$
  dimension-free bound (`rademacherComplexity_boundedAmplificationBall_le_dimRed`) unchanged.

## Source & Attribution

- **Title**: *Dimension Free Generalization Bounds for Non Linear Metric Learning*
- **Author(s)**: Mark Kozdoba, Shie Mannor
- **Copyright**: Copyright © 2021 Mark Kozdoba, Shie Mannor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.03802 (`arXiv:2102.03802v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2102.03802v1` (the latest version on arXiv).
- **Coverage**: All mathematical definitions, lemmas, theorems, corollaries, proofs, and
  mathematical remarks in Sections 1–4 and Appendices A–D of `arXiv:2102.03802v1` are formalized on
  shared matrix and empirical-process carriers (`Matrix.spectralNorm`, Frobenius `‖·‖`,
  `Matrix.colL2L1Norm`, `Matrix.maxColEuclideanNorm`, `Matrix.submatrix`,
  `ProbabilityTheory.rademacherComplexity`, `ProbabilityTheory.populationRademacherComplexity`),
  with explicit numerical constants in place of asymptotic $\overline{O}(\cdot)$ notation. Section 5
  and Appendix E report empirical SGD experiments on MNIST and 20newsgroups (the pairwise hinge-type
  loss used in Section 5 is formalized as `empiricalPairwiseLoss` in `Basic.lean`).
- **Formalization notes**: In Section 3, Equation `` omits a numerical factor
  of $4$ from $\|x_i - x'_i\|_2^2 \le 4 b^2$ under $\|x_i\|_2, \|x'_i\|_2 \le b$ (proved with sharp
  factor $4$ in `DudleySparseBound.lean`). In Section 4.2, the proof of Lemma
  `` similarly omits a factor of $4$ when bounding
  $r_j = (\phi(\langle A_{\cdot j}, x_i\rangle) - \phi(\langle A_{\cdot j}, x'_i\rangle))^2$,
  yielding the amended constant $2\sqrt{2}$ in `DimensionReduction.lean`. Verified counterexamples
  for both constant omissions are recorded in `Errata.lean` and `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Result (`arXiv:2102.03802v1`) | Lean Module | Key Declarations (`Papers.arxiv_2102_03802`) |
|:--- |:--- |:--- |
| Sections 1–2 & 4 (``, ``, ``, ``, ``, ``) | `Basic.lean` | `normalizedSqDist`, `pairedRowNormalizedSqDist`, `singleLayerEmbedding`, `inducedDistance`, `embeddingDistanceClass`, `sampleDistanceVectors`, `marginLoss`, `empiricalPairwiseLoss`, `empiricalRisk`, `expectedRisk`, `quadraticMetricRisk`, `empiricalRademacherComplexity_lossSampleClass_le`, `pac_generalization_bound_metricLearning_loss`, `pac_generalization_bound_metricLearning_abs` |
| Section 4.1, Appendix A & Appendix B (``, ``, ``, ``, ``) | `Basic.lean` | `colL2L1Ball`, `spectralColL2L1Ball`, `boundedAmplificationBall`, `colL2L1Norm_le_mul_maxColEuclideanNorm`, `spectralNorm_le_sqrt_mul_maxColEuclideanNorm`, `boundedAmplificationBall_subset_spectralColL2L1Ball`, `abs_normalizedSqDist_sub_le`, `norm_singleLayerEmbedding_le_of_le`, `inducedDistance_le_of_mem_boundedAmplificationBall`, `euclDist_sampleDistance_le_frobeniusNorm` |
| Section 4.1 & Appendix A (`\hat{\zeta}_k` factorization, Lemma 2 ``, Eq. ``) | `SparseCovering.lean` | `pairedProductMatrix`, `pairedRowNormalizedSqDist_map_pairedProductMatrix`, `sampleDistanceVectors_eq_image_pairedRowNormalizedSqDist`, `exists_finset_externalCover_mul_colL2L1Ball`, `coveringNumber_mul_colL2L1Ball_le`, `exists_finset_cover_sampleDistanceVectors`, `coveringNumber_sampleDistanceVectors_le` |
| Section 3, Section 4.1 & Appendix A (Eq. ``, Theorem 1 ``, Corollary 3 ``) | `DudleySparseBound.lean` | `expect_sup'_finset_le_dudley_of_euclCover`, `rademacherComplexity_le_dudley_of_euclCover`, `rademacherComplexity_spectralColL2L1Ball_le`, `exists_subspace_representation_sampleDistanceVectors`, `rademacherComplexity_spectralColL2L1Ball_le_min_dim`, `rademacherComplexity_boundedAmplificationBall_le_sqrt`, `rademacherComplexity_linear_le_frobenius_mul_transpose` |
| Section 2, Section 4.2 & Appendix C (Theorem 4 ``, Eq. ``, Remarks ``, ``, PAC bounds) | `BoundedAmplification.lean` | `sampleDistanceVectors_boundedAmplificationBall_eq_sum`, `rademacherComplexity_add`, `rademacherComplexity_sum`, `rademacherComplexity_smul_of_nonneg`, `rademacherComplexity_boundedAmplificationBall_eq_one`, `rademacherComplexity_boundedAmplificationBall_le_min_dim`, `rademacherComplexity_boundedAmplificationBall_le`, `rademacherComplexity_composedEmbedding_boundedAmplification_le`, `rademacherComplexity_twoLayer_boundedAmplification_le`, `sampleDistanceVectors_boundedAmplificationBall_mono_mul`, `exists_strict_growth_sampleDistanceVectors`, `pac_generalization_bound_metricLearning`, `pac_generalization_bound_spectralColL2L1Ball`, `pac_generalization_bound_boundedAmplificationBall`, `pac_generalization_bound_spectralColL2L1Ball_abs`, `pac_generalization_bound_boundedAmplificationBall_abs` |
| Section 4.2 & Appendix D (Lemma 5 ``, Eq. ``, ``) | `DimensionReduction.lean` | `colRestriction`, `colRestriction_eq_submatrix`, `colRestriction_mem_boundedAmplificationBall`, `exists_coordRestriction_sampleDistance_dist_le`, `exists_approx_boundedAmplification_sampleDistance_le`, `rademacherComplexity_approx_le`, `rademacherComplexity_boundedAmplificationBall_le_sqrt_min_dim`, `rademacherComplexity_boundedAmplificationBall_le_dimRed` |
| Section 3 & Section 4.2 constant discrepancies (`main.tex` lines 220–223, 386, 389, 394–400) | `Errata.lean` | `counterexample_linear_bound_const_one`, `counterexample_lemma5_r_bound`, `counterexample_lemma5_coordRestriction` |
