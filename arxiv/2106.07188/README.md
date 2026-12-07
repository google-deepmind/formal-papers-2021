# Formalization of *On exact estimates of the order of approximation of functions of several variables in the anisotropic Lorentz–Zygmund space*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of Gabdolla Akishev, *"On exact estimates of the order of approximation of functions of several variables in the anisotropic Lorentz-Zygmund space"* (`arXiv:2106.07188v2`, 2026-08-25; originally submitted 2021-06-20).

### 1. Section 1, Lemma 1, Part 3 (`main.tex`, line 252)

- **Compiled statement**: For $\alpha = 1$ and $0 < \beta < 1$, line 252 writes
  $$\sum_{0 < s < l} s^{-1}(l - s)^{-1} \asymp l^{-\beta}\ln(1 + l).$$
- **Note**: The exponent $-1$ on $(l - s)^{-1}$ is a typographical substitution for $-\beta$; the proof at line 312 evaluates $\sum_{0 < s < l} s^{-1}(l - s)^{-\beta}$. Since $\sum_{0 < s < l} s^{-1}(l - s)^{-1} \asymp l^{-1}\ln(1 + l)$ and $l^{-1} = o(l^{-\beta})$ for $0 < \beta < 1$, no positive lower constant $c_1 > 0$ exists for the literal sum.
- **Formal counterexample**: `Papers.arxiv_2106_07188.not_lemma_one_part_three_literal` in [`DiscreteSums.lean`](Papers/arxiv_2106_07188/DiscreteSums.lean).
- **Formalized statement**: `Papers.arxiv_2106_07188.lemma_one_part_three_repaired` in [`DiscreteSums.lean`](Papers/arxiv_2106_07188/DiscreteSums.lean) proves both the intended two-sided bound $\sum_{0 < s < l} s^{-1}(l - s)^{-\beta} \asymp l^{-\beta}\ln(1 + l)$ for $l \ge 2$ and the literal sum's true order $l^{-1}\ln(1 + l)$.

### 2. Section 1, Lemma 3 (`main.tex`, line 422)

- **Compiled statement**: For $0 < \gamma'_j \le \gamma_j$, $0 < \theta_j < \infty$, $\alpha > 0$, $\delta = \min_j (\gamma_j / \gamma'_j)$, $A = \{j : \gamma_j / \gamma'_j = \delta\}$, $j_1 = \min A$, and $j' = \max A$, line 422 states only the two-term positivity condition
  $$\min\left\{\sum_{j \in A \setminus \{j'\}} \lambda_j + \sum_{j \in A \setminus \{j_1\}} \frac{1}{\theta_j},\; \lambda_{j'} + \frac{1}{\theta_{j'}}\right\} > 0.$$
- **Note**:
  1. When $|A| \ge 3$, the stated condition omits the intermediate active-coordinate prefix positivity constraints used in the induction proof (lines 836, 846, 927, and 1033). For $m = 3$, $\bar\gamma' = \bar\gamma = (1, 1, 1)$, $\bar\theta = (2, 2, 2)$, and $\bar\lambda = (3, -3, 2)$, the literal condition holds ($\min\{1, 5/2\} = 1 > 0$) and the claimed exponent is $3$, yet evaluating the sequence at the single lattice point $(k, 0, k)$ with $n = 2k$ yields lower bound $(k + 1)^5 \gg (n + 1)^3$.
  2. When $|A| = 1$, $A = \{j_1\} = \{j'\}$, so both sums in the first argument of the `min` are empty ($0$) and the literal condition reduces to `0 > 0`, whereas the bound holds for every $\lambda_{j_1} \in \mathbb{R}$ (consistent with the proof at line 652).
- **Formal counterexamples**: `Papers.arxiv_2106_07188.not_lemma_three_literal_m_three` and `Papers.arxiv_2106_07188.not_lemma_three_literal_singleton` in [`HyperbolicCrossLemma3.lean`](Papers/arxiv_2106_07188/HyperbolicCrossLemma3.lean).
- **Formalized statement**: `Papers.arxiv_2106_07188.IsAdmissibleExponent` ([`HyperbolicCrossBase.lean`](Papers/arxiv_2106_07188/HyperbolicCrossBase.lean)) requires the prefix condition at every $k \in A \setminus \{j_1\}$ (reducing verbatim to line 422 when $|A| = 2$ and $\theta_{j'} < \infty$, holding vacuously when $|A| = 1$, and requiring nonnegativity when $\theta_k = \infty$ as in line 645), under which `lemma_three_ennreal` and `lemma_three` ([`HyperbolicCrossLemma3.lean`](Papers/arxiv_2106_07188/HyperbolicCrossLemma3.lean)) hold in full generality.

### 3. Section 1, Lemma 4 (`main.tex`, lines 1060–1067)

- **Compiled statement**: For arbitrary real weights $\gamma_j > 0$, lines 1060–1067 state a positive lower bound for the mixed sequence norm restricted to the exact lattice hyperplane $\kappa^m(n, \bar\gamma) = \{\bar s \in \mathbb{Z}_+^m : \langle \bar s, \bar\gamma \rangle = n\}$.
- **Note**: For general positive real weights $\bar\gamma$, the exact hyperplane $\kappa^m(n, \bar\gamma)$ can be empty. For $m = 2$, $\bar\gamma = (2, 2)$, $\bar\varepsilon = (2, 2)$, $\bar\lambda = (0, 0)$, and $n = 1$, every $\bar s \in \mathbb{Z}_+^2$ has $\langle \bar s, \bar\gamma \rangle = 2(s_1 + s_2) \ne 1$, so $\kappa^2(1, \bar\gamma) = \emptyset$ and the left-hand side is $0$.
- **Formal counterexample**: `Papers.arxiv_2106_07188.not_lemma_four_literal` in [`HyperbolicCrossSums.lean`](Papers/arxiv_2106_07188/HyperbolicCrossSums.lean).
- **Amended statements**: `Papers.arxiv_2106_07188.lemma_four_slab` ([`HyperbolicCrossSums.lean`](Papers/arxiv_2106_07188/HyperbolicCrossSums.lean)) establishes the lower bound for all positive real weights $\gamma_j > 0$ on the unit-step boundary slab $\{ \bar s \in \mathbb{Z}_+^m : n \le \langle \bar s, \bar\gamma \rangle < n + \gamma_1 \}$, and `Papers.arxiv_2106_07188.lemma_four_nat_weights` recovers the exact hyperplane $\kappa^m(n, \bar\gamma)$ whenever $\gamma_j \in \mathbb{N}_+$ with $\gamma_1 = 1$.

### 4. Section 2, Theorem 1 (`main.tex`, lines 1132 and 1136)

- **Compiled statement**: Line 1132 writes `$A = \min\{j : \gamma_j / \gamma'_j = 1, j = 1, \dots, m\}$` (clarified as the set $A = \{j : \gamma'_j = \gamma_j\}$ at line 1188), and line 1136 states the two-term condition
  $$\min\left\{\sum_{j \in A \setminus \{j'\}} (\beta_j - \alpha_j) + \sum_{j \in A \setminus \{j_1\}} \left(\frac{1}{\tau_j^{(2)}} - \frac{1}{\theta_j}\right),\; \beta_{j'} - \alpha_{j'} + \frac{1}{\tau_{j'}^{(2)}} - \frac{1}{\theta_{j'}}\right\} > 0.$$
- **Note**: Inheriting the same omission as Lemma 3, the literal two-term condition omits intermediate active-coordinate prefix conditions for $|A| \ge 3$, becomes `0 > 0` when $|A| = 1$, and omits the positive part $(\cdot)_+$ on $\frac{1}{\tau_j^{(2)}} - \frac{1}{\theta_j}$ (used in the conclusion at line 1145). For the all-finite parameters $m = 3$, $\bar p = (2, 2, 2)$, $\bar q = (4, 4, 4)$, $\bar r = (1, 1, 1)$, $\bar\tau^{(1)} = (2, 2, 2)$, $\bar\tau^{(2)} = (4/3, 4/3, 4/3)$, $\bar\theta = (4, 4, 4)$, $\bar\alpha = (0, 0, 0)$, $\bar\beta = (3, -3, 2)$, and $\bar\gamma = \bar\gamma' = (1, 1, 1)$, all standing hypotheses and the literal line 1136 condition hold ($\min\{1, 5/2\} = 1 > 0$) with claimed exponent $3$, yet single-shell Nikol'skii–Besov test functions supported on dyadic index $(k, 1, k)$ ($n = 2k$) force $E_n^{(\bar\gamma')}(S^{\bar r}_{\bar p,\bar\alpha,\bar\tau^{(1)},\bar\theta} B)_{\bar q,\bar\beta,\bar\tau^{(2)}} \gg 2^{-3n/4} n^5$, contradicting the claimed upper bound $O(2^{-3n/4} n^3)$.
- **Formal counterexamples**: `Papers.arxiv_2106_07188.not_theorem_one_literal_m_three` and `Papers.arxiv_2106_07188.not_theorem_one_literal_singleton` in [`MainTheorem.lean`](Papers/arxiv_2106_07188/MainTheorem.lean).
- **Amended statements**: `Papers.arxiv_2106_07188.theorem_one_exact_order` and `theorem_one_exact_order_succ` ([`MainTheorem.lean`](Papers/arxiv_2106_07188/MainTheorem.lean)) establish the exact two-sided order under the sharp prefix admissibility condition `IsAdmissibleExponent` applied to `dualGapExponent` (whose reciprocal is $(1/\tau_j^{(2)} - 1/\theta_j)_+$), and `theorem_one_card_two` recovers the literal line 1136 hypothesis when $|A| = 2$ and $\tau_{j'}^{(2)} < \theta_{j'}$.

## Source & Attribution

- **Title**: *On exact estimates of the order of approximation of functions of several variables in the anisotropic Lorentz-Zygmund space*
- **Author(s)**: Gabdolla Akishev
- **Copyright**: Copyright © 2021 Gabdolla Akishev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07188 (`arXiv:2106.07188v2`, 2026-08-25; submitted 2021-06-20); DOI: https://doi.org/10.62918/hjma.v4i1.51; Hilbert Journal of Mathematical Analysis, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This directory contains a complete Lean 4 formalization of `arXiv:2106.07188v2`, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

The formalization develops the periodic function spaces and Fourier analysis directly on the canonical torus `UnitAddTorus (Fin m)` equipped with its Haar probability measure `volume`, proves every cited intermediate embedding and multivariate Nikol'skii inequality from first principles (including the anisotropic Lorentz–Zygmund dyadic embedding and dual lower bounds used in Section 2), and establishes all results of Sections 1–2 (Lemmas 1–4, Remark 1, Theorem 1, and Remark 2) together with formal counterexamples and adjusted formulations for the statement discrepancies documented in `## Formalization Notes`.

All declarations live strictly inside `namespace Papers.arxiv_2106_07188` and are exported through [`Papers/arxiv_2106_07188.lean`](Papers/arxiv_2106_07188/).

## Section-to-Module Map

| Source section (`main.tex`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Introduction (lines 79–185): univariate & anisotropic Lorentz–Zygmund spaces $L_{p,\alpha,\tau}(\mathbb{T})$, $L^{*}_{\bar p,\bar\alpha,\bar\tau}(\mathbb{T}^m)$, zero-mean subspace | [`UnivariateLZ.lean`](Papers/arxiv_2106_07188/UnivariateLZ.lean), [`LorentzZygmund.lean`](Papers/arxiv_2106_07188/LorentzZygmund.lean) | `eLZNorm1D`, `lzNorm1D_indicator_asymp`, `eAnisotropicLZNorm`, `eAnisotropicLZNorm_same_eq_eLpNorm`, `lintegral_enorm_mul_le_eAnisotropicLZNorm_mul`, `MemAnisotropicLZ.integrable`, `MemZeroMeanAnisotropicLZ`, `hasCoordZeroMean_iff_mFourierCoeff_eq_zero` |
| Introduction (lines 140–159): mixed sequence spaces $\ell_{\bar\theta}(\mathbb{Z}_+^m)$ | [`MixedSequenceSpace.lean`](Papers/arxiv_2106_07188/MixedSequenceSpace.lean) | `eSeqNorm1D`, `eMixedSeqNorm`, `mixedSeqNorm`, `dualGapExponent`, `eMixedSeqNorm_mul_le_dualGap`, `eMixedSeqNorm_schurProd_le` |
| Section 1, Lemmas 1–2 (lines 237–402) | [`DiscreteSums.lean`](Papers/arxiv_2106_07188/DiscreteSums.lean) | `lemma_one_part_one`, `lemma_one_part_two`, `not_lemma_one_part_three_literal`, `lemma_one_part_three_repaired`, `lemma_two_decay`, `lemma_two_growth` |
| Section 1, Lemma 3 (lines 409–1057) | [`HyperbolicCrossBase.lean`](Papers/arxiv_2106_07188/HyperbolicCrossBase.lean), [`HyperbolicCrossLemma3.lean`](Papers/arxiv_2106_07188/HyperbolicCrossLemma3.lean) | `hypCrossComplement`, `minRatio`, `activeCoords`, `setExponent`, `IsAdmissibleExponent`, `lemma_three_ennreal`, `lemma_three`, `not_lemma_three_literal_singleton`, `not_lemma_three_literal_m_three` |
| Section 1, Lemma 4 & Remark 1 (lines 1059–1123) | [`HyperbolicCrossSums.lean`](Papers/arxiv_2106_07188/HyperbolicCrossSums.lean) | `not_lemma_four_literal`, `lemma_four_slab`, `lemma_four_nat_weights`, `remark_one_zero_lambda`, `remark_one_prefix_active` |
| Introduction (lines 170–190) & Section 2 relation `(69)` (lines 1199–1209): dyadic blocks, step hyperbolic cross, best approximation, Dirichlet/shell packets | [`DyadicBlocks.lean`](Papers/arxiv_2106_07188/DyadicBlocks.lean) | `dyadicShell`, `dyadicBlock`, `stepHyperbolicCross`, `IsTrigPolySupportedIn`, `eBestTrigApprox`, `bestTrigApprox`, `shellPacket`, `lzNorm1D_dirichletPacket1D_asymp`, `anisotropicLZNorm_shellPacket_asymp` |
| Section 2 prerequisites (lines 1151–1289): multivariate Nikol'skii inequality, discrete duality, anisotropic dyadic embedding `(68)`, Nikol'skii–Besov class $S^{\bar r}_{\bar p,\bar\alpha,\bar\tau,\bar\theta} B$, dual lower bound | [`NikolskiiInequality.lean`](Papers/arxiv_2106_07188/NikolskiiInequality.lean), [`SequenceDuality.lean`](Papers/arxiv_2106_07188/SequenceDuality.lean), [`AnisotropicEmbedding.lean`](Papers/arxiv_2106_07188/AnisotropicEmbedding.lean), [`Embedding.lean`](Papers/arxiv_2106_07188/Embedding.lean) | `eIteratedMixedLpNorm_trigPoly_le_eAnisotropicLZNorm`, `exists_dual_eMixedSeqNorm`, `exists_theorem_one_lower_test_set`, `eAnisotropicLZNorm_tsum_dyadic_le`, `nikolskiiBesovClass`, `eClassBestTrigApprox`, `eClassBestTrigApprox_le_dualGap_mixedSeqNorm`, `exists_shellPacket_lower_bound` |
| Section 2, Theorem 1 & Remark 2 (lines 1129–1296) | [`MainTheorem.lean`](Papers/arxiv_2106_07188/MainTheorem.lean) | `eClassBestTrigApprox_lt_top`, `theorem_one_exact_order`, `theorem_one_exact_order_succ`, `theorem_one_card_two`, `not_theorem_one_literal_m_three`, `not_theorem_one_literal_singleton`, `remark_two_temlyakov_romanyuk`, `remark_two_anisotropic_lorentz`, `remark_two_prefix_active`, `theorem_one_nontrivial_witness_m_three` |
