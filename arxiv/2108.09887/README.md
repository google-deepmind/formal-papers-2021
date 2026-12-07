# The Product of Gaussian Matrices is Close to Gaussian (`arXiv:2108.09887v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Yi Li and David P. Woodruff,
*The Product of Gaussian Matrices is Close to Gaussian* (`arXiv:2108.09887v1`, 2021), proved
entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
custom axioms or external megatheorems.

## Formalization Notes

The notes below record minor statement discrepancies observed while formalizing Yi Li and
David P. Woodruff, *The Product of Gaussian Matrices is Close to Gaussian* (`arXiv:2108.09887v1`,
submitted 2021-08-22) in Lean 4 under standard Lean axioms. Each item below cites the compiled
`.tex` location in the source archive, describes the mathematical adjustment used in
the formalization, and references a machine-checked counterexample on the intended matrix and
measure carriers.

---

### 1. Argument Order in the Jiang–Ma KL Divergence Lemma (`prelim.tex`, lines 11–15 & 26–32)

- **Compiled source (`arXiv:2108.09887v1`, `prelim.tex`, lines 11–15, Lemma 2, and Eq. (3))**:
  Lines 11–15 define
  $$D_{\mathrm{KL}}(\mu \| \nu) = \int \frac{d\mu}{d\nu} \log_2 \frac{d\mu}{d\nu} \, d\nu$$
  when $\mu \ll \nu$ (noting also a swapped $\mu, \nu$ prose guard on line 11) and $+\infty$
  otherwise. Lemma 2 then writes
  $$d_{\mathrm{KL}}\!\left(\frac{1}{\sqrt{d}} \hat{G} \,\middle\|\, \hat{Z}\right) \le C \frac{pq}{d}$$
  for the $p \times q$ top-left blocks $\hat{G}$ of $G \sim \mathcal{G}_{d, d}$ and $\hat{Z}$ of
  $Z \sim \mathcal{O}_{d, d}$, citing Theorem 1(i) of Jiang and Ma
  (*Transactions of the American Mathematical Society* 372(3), 2019, 1509–1553).
- **Observation & Lean witness**: Every orthogonal submatrix $\hat{Z}$ is supported on the compact
  ball $\{X : \|X\|_{\mathrm{op}} \le 1\}$ (in particular $|X_{1,1}| \le 1$), whereas the scaled
  Gaussian $\frac{1}{\sqrt{d}} \hat{G}$ has strictly positive density on all of
  $\mathbb{R}^{p \times q}$. Thus $\frac{1}{\sqrt{d}} \hat{G}$ is not absolutely continuous with
  respect to $\hat{Z}$, and $D_{\mathrm{KL}}(\frac{1}{\sqrt{d}} \hat{G} \| \hat{Z}) = \infty$ for
  all $1 \le p, q \le d$ (`erratum_jiang_KL_reversed_eq_top` and
  `erratum_jiang_KLBits_reversed_eq_top` in `HaarSubmatrixDensity.lean`). Conversely, for
  $p + q \le d$, $\hat{Z}$ is absolutely continuous with respect to Lebesgue and Gaussian measure
  (`haarSubmatrixMeasure_eq_withDensity`).
- **Resolution**: In accordance with Jiang and Ma (2019, Theorem 1(i)), the finite KL bound holds in
  the direction $D_{\mathrm{KL}}(\hat{Z} \| \frac{1}{\sqrt{d}} \hat{G}) \le 16 \frac{pq}{d}$ (nats;
  $\le 24 \frac{pq}{d}$ in bits) for $4 p q \le d$ (`klDiv_haarSubmatrix_scaledGaussian_le` and
  `klDivBits_haarSubmatrix_scaledGaussian_le` in `JiangKL.lean`). Since total variation distance is
  symmetric and bounded above by $1$, Pinsker's inequality yields the unconditional symmetric bound
  $$d_{TV}\!\left(\frac{1}{\sqrt{d}} \hat{G}, \hat{Z}\right) \le 3 \sqrt{\frac{pq}{d}}$$
  for all $1 \le p, q \le d$ (`tvDistHalf_scaledGaussian_haarSubmatrix_le`), which is all that
  Section 3 uses downstream.

---

### 2. Matrix Dimension of the Orthogonal Factor $L$ (`upperbound.tex`, lines 13–20)

- **Compiled source (`arXiv:2108.09887v1`, `upperbound.tex`, lines 13–20)**: Lemma 5 (the first
  lemma of Section 3) assumes $p q \le \beta d$ and $p q \le \beta d'$ with $\beta < 1$, takes
  $A \in \mathbb{R}^{p \times d}$, $G \sim \frac{1}{\sqrt{d}} \mathcal{G}_{d, d'}$,
  $L \sim \mathcal{O}_{d', d}$, and $Z \sim \mathcal{O}_{q, d}$, and bounds
  $d_{TV}(A G L, A Z^\top) \le C \sqrt{pq / d}$.
- **Observation & Lean witness**: Under $1 \le p, q$, $\beta < 1$, and $p q \le \beta d$, one has
  $q \le p q \le \beta d < d$, so $q < d$ and $d \ne q$ (`erratum_upperbound_lemma_shape_mismatch`
  in `UpperBound.lean`). If $L$ had shape $d' \times d$, then $A G L$ would have shape $p \times d$
  while $A Z^\top$ has shape $p \times q$ (and $\mathcal{O}_{d', d}$ is empty whenever $d' > d$).
  As the proof in lines 23–26 confirms ($X \in \mathbb{R}^{p \times q}$), $L$ is intended to be a
  $d' \times q$ matrix with orthonormal columns, i.e., $L^\top \sim \mathcal{O}_{q, d'}$.
- **Resolution**: `tvDistHalf_mul_gaussian_orth_le` and `tvDistHalf_mul_gaussian_orth_le_of_beta`
  in `UpperBound.lean` formalize the lemma with $L^\top \sim \mathcal{O}_{q, d'}$ ($q \le d'$),
  giving $A G L \in \mathbb{R}^{p \times q}$ matching $A Z^\top$.

---

### 3. Role of $d_{r-1} = d_1$ Across Upper and Lower Bounds (`upperbound.tex`, lines 38–69; `lowerbound.tex`, lines 33–39)

- **Compiled source (`arXiv:2108.09887v1`, `main.tex`, lines 140–153; `upperbound.tex`, lines 3 &
  38–69; `lowerbound.tex`, lines 33–39)**: Section 3 defines $W_i = \frac{1}{\sqrt{d_i}} G_i$ for
  $i \le r - 1$ and $W_r = \frac{1}{\sqrt{d_1}} G_r$ under the standing Section 3 assumption
  $d_{r-1} = d_1$, and uses $d_{r-1} = d_1$ in the first inductive step of Theorem 2
  (line 47, where $W_{r-1} \in \mathbb{R}^{d_{r-2} \times d_{r-1}}$ and
  $W_r \in \mathbb{R}^{d_{r-1} \times q}$). Meanwhile, Theorem 3
  (`lowerbound.tex`, line 34) writes $d_1 = d_r$ (whereas $d_r = q$ in `upperbound.tex`, line 3).
- **Resolution**: In `UpperBound.lean`, the standing Section 3 hypothesis $d_{r-1} = d_1$ is made
  explicit on `tvDistHalf_normalizedGaussianProduct_twoFactor_le`,
  `tvDistHalf_normalizedGaussianProduct_single_le`, and part `(a)` of `main_theorem` (`C_1 = 3`).
  In `CoupledRecurrence.lean` and `LowerBound.lean`, both Lemma 7
  (`variance_schattenFourPow_normalizedGaussianProduct_le`) and Theorem 3 / Theorem 1
  part `(b)` (`tvDistHalf_normalizedGaussianProduct_single_ge`, `main_theorem.2`) hold in full
  generality without assuming either $d_{r-1} = d_1$ or $d_1 = d_r$.

---

### 4. Denominator $d_r^2$ vs. $d_1^2$ in Lemma 6 (`lowerbound.tex`, lines 17–22 & 135–140)

- **Compiled source (`arXiv:2108.09887v1`, `lowerbound.tex`, lines 17–22 and Eq. (4) on lines
  135–140)**: Lemma 6 (line 20) and line 138 write $d_r^2$ in
  the denominator of $\mathbb{E}[h(A_r)]$:
  $$\frac{pq(p+q+1)}{d_r^2} + (1 + o(1)) \frac{pq(p-1)(q-1)}{d_r^2} \sum_{j=1}^{r-1} \frac{1}{d_j},$$
  whereas line 137 immediately preceding line 138 derives the exact prefactor
  $\frac{1}{d_1^2 d_2^2 \cdots d_{r-1}^2 d_1^2}$, whose leftover factor after dividing $S_3$ and
  $S_6$ by $\prod_{i=1}^{r-1} d_i^2$ is $\frac{1}{d_1^2}$ (matching the normalization
  $\frac{1}{\sqrt{d_1}} G_1$ and $\frac{1}{\sqrt{d_1}} G_r$ in `A_r`, where $d_r = q$).
- **Observation & Lean witnesses**:
  1. Finite-dimensional witness (`erratum_lemma1_dr_sq_counterexample` in `MeanMoments.lean`): for
     $r = 2$ and $(p, d_1, q) = (2, 4, 2)$ ($d_i \ge \max(p, q)$),
     $\mathbb{E}[h(A_2)] = \frac{31}{16} < 5 = \frac{pq(p+q+1)}{d_2^2}$.
  2. Asymptotic witness (`erratum_lemma1_dr_sq_tendsto_quarter` in `LowerBound.lean`): for $r = 2$
     and $d(n) = (n, 2n, n)$ with $p, q, d_1 \to \infty$ and $d_1 \ge \max(p, q)$, the ratio of
     $\mathbb{E}[h(A_2)]$ to the expression with $d_2^2$ converges to $\frac{1}{4} \ne 1$.
- **Resolution**: Formalized with $d_1^2$ in the denominator, matching line 137: exact closed form
  `integral_schattenFourPow_normalizedGaussianProduct`, non-asymptotic lower bound
  `integral_schattenFourPow_normalizedGaussianProduct_sub_single_ge`, uniform relative error bound
  `abs_mean_schattenFourPow_diff_div_sub_one_le`, and asymptotic limits
  `mean_schattenFourPow_diff_tendsto_one` and `mean_schattenFourPow_tendsto_one` in
  `MeanMoments.lean`.

---

### 5. Cross-Term Coefficient $2 q^3$ vs. $4 q^3$ in Step 2b (`lowerbound.tex`, lines 413–419)

- **Compiled source (`arXiv:2108.09887v1`, `lowerbound.tex`, Eq. (10), lines 413–419)**: Expanding
  $\mathrm{Var}(2 q \|M\|_F^2 + q^2 \mathrm{tr}^2(M))$ by
  Cauchy–Schwarz, line 417 writes cross-term coefficient $2 q^3$:
  $$4 q^2 \mathrm{Var}(\|M\|_F^2) + q^4 \mathrm{Var}(\mathrm{tr}^2(M))
    + 2 q^3 \sqrt{\mathrm{Var}(\|M\|_F^2)\,\mathrm{Var}(\mathrm{tr}^2(M))}.$$
- **Observation & Lean witness**: Since $\mathrm{Var}(a X + b Y) = a^2 \mathrm{Var}(X) + b^2
  \mathrm{Var}(Y) + 2 a b \,\mathrm{Cov}(X, Y)$ with $a = 2q$ and $b = q^2$, the cross-term
  coefficient is $2 \cdot (2q) \cdot q^2 = 4 q^3$. For $p = q = 1$ and $M = (2 + \varepsilon) I_1$
  with Rademacher $\varepsilon \in \{\pm 1\}$ ($M$ positive definite almost surely),
  $\mathrm{Var}(2 q \mathrm{tr}(M^2) + q^2 \mathrm{tr}(M)^2) = 144 > 112$
  (`erratum_step2b_cross_term_counterexample` in `VarianceGrowth.lean`).
- **Resolution**: `variance_step2b_le` in `VarianceGrowth.lean` proves the inequality with the exact
  $4 q^3$ cross-term coefficient, which feeds cleanly into the Step 3 coupled recurrence
  (`CoupledRecurrence.lean`).

---

### 6. Asymptotic Factor in the $r = 2$ Variance-to-Mean Ratio (`exact_variance.tex`, lines 140–146)

- **Compiled source (`arXiv:2108.09887v1`, `exact_variance.tex`, lines 140–146)**: After deriving
  the exact polynomial $\mathrm{Var}(\mathrm{tr}((G^\top G)^2)) = 4 p q (5 + 5 p + 5 q + 2 p^2 +
  5 p q + 2 q^2)$ on line 140, line 145 states without an asymptotic $(1 + o(1))$ factor that
  $$\frac{\sqrt{\mathrm{Var}(\mathrm{tr}((\frac{1}{\sqrt{d}} G^\top \cdot \frac{1}{\sqrt{d}} G)^2))}}{p^2 q^2 / d^3}
    \le \frac{6 d}{\max\{p, q\}^{1/2} \min\{p, q\}^{3/2}}$$
  (where the numerator variance is for $A_1 = \frac{1}{\sqrt{d}} G$ with variance prefactor
  $1 / d^4$, matching line 140).
- **Observation & Lean witnesses**: Along the diagonal $p = q = n \ge 1$ and any $d \ge 1$,
  $4 n^2 (5 + 10 n + 9 n^2) = 36 n^4 + 40 n^3 + 20 n^2 > 36 n^4 = (6 n^2)^2$, so the ratio is
  $\frac{d}{n^2} \sqrt{36 + 40/n + 20/n^2} > \frac{6 d}{n^2}$ for every finite $n \ge 1$ (in
  particular $\sqrt{96} > 6$ at $n = d = 1$; see `erratum_exact_variance_factor_six_counterexample`
  and `erratum_exact_variance_factor_six_diagonal` in `ExactVariance.lean`).
- **Resolution**: `ExactVariance.lean` proves both the exact identity
  `variance_schattenFourPow_singleNormalizedGaussianLaw` for all $p, q, d_1$, the unconditional
  finite-sample bound `variance_schattenFourPow_scaled_ratio_le_ten` (with constant $10$ for all
  $1 \le p, q, d$), and the asymptotic bound `variance_schattenFourPow_scaled_ratio_eventually_le`
  (with constant $6 + \varepsilon$ for every $\varepsilon > 0$ once $\max(p, q)$ is sufficiently
  large).

## Source & Attribution

- **Title**: *The Product of Gaussian Matrices is Close to Gaussian*
- **Author(s)**: Yi Li, David P. Woodruff
- **Copyright**: Copyright © 2021 Yi Li, David P. Woodruff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.09887 (`arXiv:2108.09887v1`, submitted 2021-08-22);
  arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Explicit Constants

Let $r = k + 2 \ge 2$ and let $G_1, \dots, G_r$ be independent standard Gaussian matrices with
$G_i \sim \mathcal{G}_{d_{i-1}, d_i}$ ($p = d_0 \ge 1$, $q = d_r \ge 1$, and
$d_i \ge \max(p, q)$ for $1 \le i \le r - 1$). Comparing the normalized matrix product
$$A_r = \left(\frac{1}{\sqrt{d_1}} G_1\right) \left(\frac{1}{\sqrt{d_2}} G_2\right) \cdots
  \left(\frac{1}{\sqrt{d_{r-1}}} G_{r-1}\right) \left(\frac{1}{\sqrt{d_1}} G_r\right)$$
against a single normalized Gaussian matrix $A_1 = \frac{1}{\sqrt{d_1}} G'_1$
($G'_1 \sim \mathcal{G}_{p, q}$) in total variation distance
$d_{TV}(\mu, \nu) = \sup_E |\mu(E) - \nu(E)| = \frac{1}{2} \mathrm{tvDist}(\mu, \nu)$, Theorem 1
(`main_theorem`) establishes both halves of the sharp dimension threshold under standard Lean
axioms with explicit constants $C_1 = 3$ and $C_2 = 20 \cdot 279936010$:

1. **Upper bound (`tvDistHalf_normalizedGaussianProduct_single_le`, `main_theorem.1`)**:
   If $d_{r-1} = d_1$, then
   $$d_{TV}(A_r, A_1) \le 3 \sum_{i=1}^{r-1} \sqrt{\frac{pq}{d_i}}.$$
2. **Lower bound (`tvDistHalf_normalizedGaussianProduct_single_ge`, `main_theorem.2`)**:
   Without requiring $d_{r-1} = d_1$ (or $q \ge p$), whenever
   $$\sum_{j=1}^{r-1} \frac{1}{d_j} \ge
     \frac{(20 \cdot 279936010)^r}{\max(p, q)^{1/2} \min(p, q)^{3/2}},$$
   one has $d_{TV}(A_r, A_1) \ge \frac{2}{3}$.

All intermediate sections and appendices of `arXiv:2108.09887v1` — including the exact matrix-beta
density and quantitative KL/TV bound for submatrices of Haar-distributed orthogonal matrices
(Jiang and Ma, 2019), minimal Cholesky/LQ rotational invariance, the fourth-order moment
recurrences $S_1$–$S_6$, the Gaussian Poincaré conditional variance steps 1a–2b, eighth-moment
Gaussian operator-norm bounds, the Step 3 rank-$p$ coupled $(U_m, V_m)$ recurrence, and the exact
$r = 2$ Schatten-4 variance polynomial $4 p q (5 + 5 p + 5 q + 2 p^2 + 5 p q + 2 q^2)$ — are
proved from first principles on `Mathlib`, `TauCeti`, and `PaperLib` carriers inside
`namespace Papers.arxiv_2108_09887`. Minor compiled-source statement discrepancies and their
formal counterexamples are documented in `## Formalization Notes`.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2108_09887` and are re-exported by
[`Papers/arxiv_2108_09887.lean`](Papers/arxiv_2108_09887/):

- [`Defs.lean`](Papers/arxiv_2108_09887/Defs.lean): Normalized Gaussian matrix products (`normalizedGaussianProduct`,
  `normalizedGaussianProductLaw`, `normalizedPrefixProdLaw`, `singleNormalizedGaussianLaw`), Haar
  orthonormal row and submatrix laws (`haarOrthonormalRowsMeasure`, `haarSubmatrixMeasure`),
  total variation distance `tvDistHalf`, base-2 KL divergence `klDivBits`, and Gram trace
  functionals `schattenFourPow` and `gramTraceSq`.
- [`Preliminaries.lean`](Papers/arxiv_2108_09887/Preliminaries.lean): Pinsker's inequality (`tvDistHalf_le_sqrt_half_klDiv`,
  `tvDistHalf_le_sqrt_half_klDivBits`), Gaussian Poincaré inequality on matrices
  (`variance_le_sum_integral_fderiv_sq_stdGaussianMatrix`), Shebrawi–Albadawi positive-semidefinite
  trace inequality (`trace_mul_pow_le_min`), and eighth-moment Gaussian operator-norm bound
  (`integral_opNorm_pow_eight_stdGaussianMatrix_le`).
- [`HaarSubmatrixDensity.lean`](Papers/arxiv_2108_09887/HaarSubmatrixDensity.lean): Exact Lebesgue density
  $\det(I_p - Z Z^\top)^{(d - p - q - 1)/2}$ of a $p \times q$ submatrix of a Haar orthogonal
  matrix (`haarSubmatrixMeasure_eq_withDensity`) and reversed-KL infinite counterexamples.
- [`JiangKL.lean`](Papers/arxiv_2108_09887/JiangKL.lean): Quantitative Jiang–Ma KL divergence bound
  (`klDiv_haarSubmatrix_scaledGaussian_le`, `klDivBits_haarSubmatrix_scaledGaussian_le`) and
  unconditional total variation bound (`tvDistHalf_scaledGaussian_haarSubmatrix_le`).
- [`TVDataProcessing.lean`](Papers/arxiv_2108_09887/TVDataProcessing.lean): Total variation data-processing and product
  inequalities, minimal LQ orthogonal factorization (`exists_square_factor_mul_orthogonal`), and
  Cholesky–Haar independence (`exists_measure_mul_haar_eq_scaledStdGaussianMatrix`).
- [`UpperBound.lean`](Papers/arxiv_2108_09887/UpperBound.lean): Gaussian-times-orthogonal TV lemma
  (`tvDistHalf_mul_gaussian_orth_le`), multi-factor reduction to two factors
  (`tvDistHalf_normalizedGaussianProduct_twoFactor_le`), four-step $r = 2$ comparison
  (`tvDistHalf_twoFactorGaussianLaw_single_le`), Corollary 1
  (`tvDistHalf_normalizedGaussianProduct_single_le`), and non-vacuity witness.
- [`MeanMoments.lean`](Papers/arxiv_2108_09887/MeanMoments.lean): Bilateral orthogonal invariance (`IsBilatOrthInvariant`),
  fourth-order entrywise moments `momentS1`–`momentS6`, Proposition 1, exact
  recurrence and closed form `integral_schattenFourPow_normalizedGaussianProduct`, and repaired
  Lemma 6 (`mean_schattenFourPow_tendsto_one`, `mean_schattenFourPow_diff_tendsto_one`,
  `integral_schattenFourPow_normalizedGaussianProduct_sub_single_ge`).
- [`QuadTraceForms.lean`](Papers/arxiv_2108_09887/QuadTraceForms.lean), [`VarianceStep.lean`](Papers/arxiv_2108_09887/VarianceStep.lean),
  [`VarianceGrowth.lean`](Papers/arxiv_2108_09887/VarianceGrowth.lean): Product-measure law of total variance, quadratic
  trace functionals `quadTraceFour` and `quadTraceSq`, Fréchet derivatives, spectral
  diagonalization, Steps 1a–1b (`variance_quadTraceFour_stdGaussianMatrix_le`, `variance_step1b_le`),
  Steps 2a–2b (`variance_quadTraceSq_stdGaussianMatrix_le`, `variance_step2b_le`), and operator-norm
  geometric growth bounds.
- [`CoupledRecurrence.lean`](Papers/arxiv_2108_09887/CoupledRecurrence.lean): Rank-$p$ minimal-LQ reduction, Step 3 coupled
  variance and fourth-order trace recurrence, and Lemma 7
  (`variance_schattenFourPow_normalizedGaussianProduct_le`).
- [`ExactVariance.lean`](Papers/arxiv_2108_09887/ExactVariance.lean): Appendix C covariance decomposition `covU1`–`covU7`,
  exact single-Gaussian Schatten-4 variance `variance_schattenFourPow_stdGaussianMatrix` and
  `variance_schattenFourPow_singleNormalizedGaussianLaw`, and repaired $r = 2$ variance-to-mean
  ratio bounds (`variance_schattenFourPow_scaled_ratio_le_ten`,
  `variance_schattenFourPow_scaled_ratio_eventually_le`).
- [`LowerBound.lean`](Papers/arxiv_2108_09887/LowerBound.lean): Chebyshev TV distinguishing lemma
  (`tvDistHalf_ge_two_thirds_of_variance_le`), Theorem 3
  (`tvDistHalf_normalizedGaussianProduct_single_ge`), `main_theorem`, asymptotic Lemma 6
  denominator witness (`erratum_lemma1_dr_sq_tendsto_quarter`), and simultaneous non-vacuity
  witness (`exists_lowerbound_nonvacuous_witness`).

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Theorem 1 (`main.tex:140-153`) | `main_theorem`, `tvDistHalf_normalizedGaussianProduct_single_le`, `tvDistHalf_normalizedGaussianProduct_single_ge` | Explicit dimension tuple `d : Fin (k + 3) → ℕ` ($r = k + 2 \ge 2$), `1 ≤ d 0`, `1 ≤ d (Fin.last (k + 2))`, `max(p, q) ≤ d_i` for $1 \le i \le r - 1$; part (a) takes `d_{r-1} = d_1`, while part (b) drops `d_{r-1} = d_1` and takes the $\sum 1/d_j$ threshold with $C_2 = 20 \cdot 279936010$; bare `#check` infers all instances | Part (a): `tvDistHalf (normalizedGaussianProductLaw d) (singleNormalizedGaussianLaw ...) ≤ 3 * ∑ √(pq / d_i)`; Part (b): `2 / 3 ≤ tvDistHalf ...` | `normalizedGaussianProductLaw`, `singleNormalizedGaussianLaw` on `TauCeti.Probability.stdGaussianMatrix` / `scaledGaussianMatrix`, `tvDistHalf` on `MeasureTheory.tvDist` | Simultaneous non-degenerate $r = 3$ witness `exists_lowerbound_nonvacuous_witness` inhabits all hypotheses of parts (a) and (b); `[0, 1]` TV normalization matches `prelim.tex:9` | `GENERALIZES` |
| Lemma 1 (`prelim.tex:20-22`) | `tvDistHalf_le_sqrt_half_klDiv`, `tvDistHalf_le_sqrt_half_klDivBits` | Arbitrary measurable space `[MeasurableSpace α]` and probability measures `μ ν : Measure α` (`[IsProbabilityMeasure μ] [IsProbabilityMeasure ν]`), generalizing $\mathbb{R}^m$, with `klDiv μ ν ≠ ⊤` / `klDivBits μ ν ≠ ⊤` guards against Mathlib's totalized `ENNReal.toReal ⊤ = 0`; bare `#check` infers all instances | `tvDistHalf μ ν ≤ √((1/2) * (klDiv μ ν).toReal)` and `≤ √((1/2) * (klDivBits μ ν).toReal)` for base-2 `klDivBits` | `tvDistHalf` (`MeasureTheory.tvDist`), `InformationTheory.klDiv`, `klDivBits` | Derived from `TauCeti.etvDist_sq_le_two_mul_klDiv`; `klDiv ≠ ⊤` / `klDivBits ≠ ⊤` guard `ENNReal.toReal ⊤ = 0` and are verified on non-degenerate Gaussian/Haar laws in `JiangKL.lean` | `GENERALIZES` |
| Lemma 2 (`prelim.tex:26-32`, Eq. (3)) | `klDiv_haarSubmatrix_scaledGaussian_le`, `klDivBits_haarSubmatrix_scaledGaussian_le`, `tvDistHalf_scaledGaussian_haarSubmatrix_le`, `erratum_jiang_KL_reversed_eq_top` | Positive dimensions `1 ≤ p`, `1 ≤ q`; KL bound takes `4 * p * q ≤ d` in the repaired direction $\hat{Z} \ll \frac{1}{\sqrt{d}} \hat{G}$, while symmetric TV bound holds for all `p ≤ d`, `q ≤ d` | `klDiv (haarSubmatrixMeasure hp hq) (scaledStdGaussianMatrix p q (√d)⁻¹) ≤ 16 * p * q / d` (`≤ 24 * p * q / d` in bits) and `tvDistHalf ≤ 3 * √(pq / d)` | `haarSubmatrixMeasure` on `MeasureTheory.orthogonalHaarProbMeasure`, `scaledStdGaussianMatrix`, `InformationTheory.klDiv`, `tvDistHalf` | Reversed KL order shown equal to `⊤` for all $1 \le p, q \le d$ in `erratum_jiang_KL_reversed_eq_top` (`## Formalization Notes` §1); non-degenerate for all $4pq \le d$ | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Lemma 3 (Poincaré inequality, `prelim.tex:49-54`) | `variance_le_sum_integral_fderiv_sq_pi_gaussianReal`, `variance_le_sum_integral_fderiv_sq_stdGaussianMatrix` | `ContDiff ℝ 1 f`, `MemLp f 2` under standard Gaussian measure, and `MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2` (standard $L^2$ domain conditions making both sides finite) | `Var[f; stdGaussianMatrix p q] ≤ ∑ i, ∑ j, ∫ G, (fderiv ℝ f G (Matrix.single i j 1)) ^ 2 ∂(stdGaussianMatrix p q)` | `ProbabilityTheory.variance`, `fderiv`, `TauCeti.Probability.stdGaussianMatrix`, `TauCeti.Probability.variance_le_sum_integral_fderiv_sq_pi` | Proved for all $C^1$ (`ContDiff ℝ 1`) tests via `exists_contDiff_hasCompactSupport_approximation`; verified on `quadTraceFour` and `quadTraceSq` | `FAITHFUL` |
| Lemma 4 (`prelim.tex:56-61`) | `trace_mul_pow_le_min`, `trace_mul_pow_le_opNorm_pow_mul_trace_pow` | `A B : Matrix (Fin n) (Fin n) ℝ` with `hA : A.PosSemidef`, `hB : B.PosSemidef`, and integer exponent `k : ℕ` with `1 ≤ k` | `((A * B) ^ k).trace ≤ min (‖A‖ ^ k * (B ^ k).trace) (‖B‖ ^ k * (A ^ k).trace)` | `Matrix.PosSemidef`, `Matrix.trace`, L2 operator norm `‖·‖` (`Matrix.Norms.L2Operator`) | Applies to any PSD matrices $A, B$ ($n \ge 1, k \ge 1$), e.g. $M$ and $G G^\top$ in `VarianceGrowth.lean`; exact equality when $A = I_n$ | `FAITHFUL` |
| Lemma 5 (`upperbound.tex:13-20`) | `tvDistHalf_mul_gaussian_orth_le`, `tvDistHalf_mul_gaussian_orth_le_of_beta`, `tvDistHalf_rand_mul_gaussian_orth_le`, `erratum_upperbound_lemma_shape_mismatch` | `1 ≤ p`, `1 ≤ q`, `p ≤ d`, `q ≤ d`, `q ≤ d'`, deterministic `A : Matrix (Fin p) (Fin d) ℝ` (or random `μA`); repairs `L ∼ O_{d',d}` to `Lᵀ ∼ O_{q,d'}` | `tvDistHalf (law(A G L)) (law(A Zᵀ)) ≤ 3 * √(pq / d)` | `scaledStdGaussianMatrix`, `haarOrthonormalRowsMeasure`, `Matrix.transpose`, `tvDistHalf` | `erratum_upperbound_lemma_shape_mismatch` proves $q < d$ (`d ≠ q`) under $pq \le \beta d, \beta < 1$ (`## Formalization Notes` §2); `tvDistHalf_mul_gaussian_orth_le_of_beta` specializes directly to $\beta < 1$ | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Theorem 2 (`upperbound.tex:38-43`) | `tvDistHalf_normalizedGaussianProduct_twoFactor_le`, `tvDistHalf_normalizedGaussianProduct_twoFactor_le_inner`, `tvDistHalf_normalizedGaussianProduct_twoFactor_le_sum_all` | `d : Fin (k + 3) → ℕ`, `1 ≤ d 0`, `1 ≤ d (Fin.last (k + 2))`, `max(p, q) ≤ d_i` ($1 \le i \le r - 1$), and Section 3 standing assumption `d ⟨k + 1, _⟩ = d 1` | `tvDistHalf (normalizedGaussianProductLaw d) (twoFactorGaussianLaw p q d_1) ≤ 3 * ∑_{i=2}^{r-1} √(pq / d_i)` (and weakened `∑_{i=1}^r` headline bound) | `normalizedGaussianProductLaw`, `twoFactorGaussianLaw`, `tvDistHalf` | Proves both the sharp proof conclusion (`upperbound.tex:59`, sum over $i = 2, \dots, r-1$) and the stated `i = 1, \dots, r` bound (`upperbound.tex:40`) with $C = 3$ | `FAITHFUL` |
| Corollary 1 (`upperbound.tex:64-69`) | `tvDistHalf_normalizedGaussianProduct_single_le`, `tvDistHalf_twoFactorGaussianLaw_single_le` | `d : Fin (k + 3) → ℕ`, `1 ≤ d 0`, `1 ≤ d (Fin.last (k + 2))`, `max(p, q) ≤ d_i` ($1 \le i \le r - 1$), and `d ⟨k + 1, _⟩ = d 1` | `tvDistHalf (normalizedGaussianProductLaw d) (singleNormalizedGaussianLaw p q d_1) ≤ 3 * ∑_{i=1}^{r-1} √(pq / d_i)` | `normalizedGaussianProductLaw`, `singleNormalizedGaussianLaw`, `twoFactorGaussianLaw`, `tvDistHalf` | Witness `exists_upperbound_nonvacuous_witness` checks `d = ![2, 256, 256, 2]` giving bound `3 / 4 < 1` | `FAITHFUL` |
| Lemma 6 (`lowerbound.tex:17-22`, Eq. (4)) | `integral_schattenFourPow_normalizedGaussianProduct`, `mean_schattenFourPow_tendsto_one`, `mean_schattenFourPow_diff_tendsto_one`, `integral_schattenFourPow_normalizedGaussianProduct_sub_single_ge`, `erratum_lemma1_dr_sq_counterexample`, `erratum_lemma1_dr_sq_tendsto_quarter` | Sequence `d : ℕ → Fin (k + 3) → ℕ` with `Tendsto (fun n ↦ d n i) atTop atTop` for all $i$ (without needing $d_i \ge \max(p, q)$); exact formula holds for all `d` | Ratio of `∫ schattenFourPow ∂(normalizedGaussianProductLaw (d n))` to $\frac{pq(p+q+1)}{d_1^2} + \frac{pq(p-1)(q-1)}{d_1^2}\sum_{j=1}^{r-1} \frac{1}{d_j}$ tends to `1` (repairing `d_r^2` to `d_1^2`) | `schattenFourPow`, `normalizedGaussianProductLaw`, `gaussianProductS3`, `gaussianProductS6`, `Filter.Tendsto` | Both finite (`d = ![2, 4, 2]`) and asymptotic (`d n = ![n, 2n, n]`, limit `1/4 ≠ 1`) counterexamples to `d_r^2` proved (`## Formalization Notes` §4) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Proposition 1 (`lowerbound.tex:96-98`) & mean recurrences (`appendix.tex:2-32`) | `prop_simple_prop_mul_stdGaussianMatrix`, `momentS1_mul_stdGaussianMatrix`–`momentS6_mul_stdGaussianMatrix`, `integral_schattenFourPow_chainPrefixProd` | Probability measure `μB` with fourth-moment entries `MemLp (fun B ↦ B i k) 4 μB` (and `IsBilatOrthInvariant μB` for row symmetry / index-free `S_1`–`S_6`) | `(A = B G)` satisfies `E[A_{i_1,j}^4] = E[A_{i_2,j}^4]` and exact linear recurrences for `momentS1`–`momentS6`, yielding closed-form `S_3, S_4, S_1, S_6` on chains | `IsBilatOrthInvariant`, `momentS1`–`momentS6`, `stdGaussianMatrix`, `chainPrefixProd` | Verified on `stdGaussianMatrix` and iterated across `chainPrefixProd` for all $r \ge 1$ | `FAITHFUL` |
| Steps 1a–2b variance & operator-norm bounds (`lowerbound.tex:146-419`, `appendix.tex:34-93`) | `variance_prod_eq_integral_variance_add_variance_integral`, `variance_quadTraceFour_stdGaussianMatrix_le`, `variance_step1b_le`, `variance_quadTraceSq_stdGaussianMatrix_le`, `variance_step2b_le`, `erratum_step2b_cross_term_counterexample`, `integral_quadTraceFour_pow_two_le` | `M.PosSemidef` (or `Mᵀ = M` for conditional expectations) and `1 ≤ p` on operator-norm growth bounds; `MemLp` square-integrability on outer random `M` | Conditional variances bounded with constants `160` (Step 1a) and `128` (Step 2a); Step 2b cross-term repaired from `2 q^3` to `4 q^3`; geometric growth constant `279936000` | `quadTraceFour`, `quadTraceSq`, `ProbabilityTheory.variance`, `stdGaussianMatrix` | `erratum_step2b_cross_term_counterexample` refutes `2 q^3` (`144 > 112` at $p = q = 1$, `## Formalization Notes` §5); instantiated across every step of `CoupledRecurrence.lean` | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Lemma 7 (`lowerbound.tex:24-29`) | `variance_schattenFourPow_normalizedGaussianProduct_le` | `d : Fin (k + 3) → ℕ`, `1 ≤ d 0`, `1 ≤ d (Fin.last (k + 2))`, and `max(p, q) ≤ d_i` for $1 \le i \le r - 1$ (holds for all finite dimensions, without "sufficiently large" restriction) | `Var[schattenFourPow; normalizedGaussianProductLaw d] ≤ 279936010 ^ (k + 2) * (p^3 q + p q^3) / d_1^4` | `schattenFourPow`, `normalizedGaussianProductLaw`, `ProbabilityTheory.variance` | Non-asymptotic bound valid for all $1 \le p, q$ and $d_i \ge \max(p, q)$ with explicit base $C = 279936010$ | `GENERALIZES` |
| Theorem 3 (`lowerbound.tex:33-39`) | `tvDistHalf_normalizedGaussianProduct_single_ge`, `tvDistHalf_ge_two_thirds_of_variance_le` | `d : Fin (k + 3) → ℕ`, `1 ≤ d 0`, `1 ≤ d (Fin.last (k + 2))`, `max(p, q) ≤ d_i` ($1 \le i \le r - 1$), and $\sum_{j=1}^{r-1} 1/d_j \ge C_2^r / (\max^{1/2} \min^{3/2})$ with $C_2 = 20 \cdot 279936010$; drops `d_1 = d_r` and asymptotic largeness | `2 / 3 ≤ tvDistHalf (normalizedGaussianProductLaw d) (singleNormalizedGaussianLaw p q d_1)` | `tvDistHalf`, `normalizedGaussianProductLaw`, `singleNormalizedGaussianLaw` | `min_ge_two_of_sum_inv_ge` automatically deduces $p, q \ge 2$ from the sum hypothesis; inhabited by `exists_lowerbound_nonvacuous_witness` | `GENERALIZES` |
| Appendix C exact $r = 2$ variance (`exact_variance.tex:1-147`) | `covU1_stdGaussianMatrix`–`covU7_stdGaussianMatrix`, `variance_schattenFourPow_stdGaussianMatrix`, `variance_schattenFourPow_singleNormalizedGaussianLaw`, `variance_schattenFourPow_scaled_ratio_le_ten`, `variance_schattenFourPow_scaled_ratio_eventually_le`, `erratum_exact_variance_factor_six_counterexample` | Exact polynomial holds for all `p q d1 : ℕ`; unconditional ratio bound (`C = 10`) holds for `1 ≤ p, q, d`; asymptotic ratio bound (`6 + ε`) holds for `max p q ≥ N(ε)` | `Var[schattenFourPow; stdGaussianMatrix p q] = 4 p q (5 + 5 p + 5 q + 2 p^2 + 5 p q + 2 q^2)`, unconditional ratio `≤ 10 d / (max^{1/2} min^{3/2})`, and eventual `≤ (6 + ε) d / (max^{1/2} min^{3/2})` | `covU1`–`covU7`, `schattenFourPow`, `stdGaussianMatrix`, `singleNormalizedGaussianLaw` | `erratum_exact_variance_factor_six_counterexample` and `erratum_exact_variance_factor_six_diagonal` prove strict violation of bare constant `6` at finite $n$ (`## Formalization Notes` §6) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
