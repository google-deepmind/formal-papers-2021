# Approximate MDS Property of Linear Codes (`arXiv:2108.07651v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ghurumuruhan Ganesan, *"Approximate MDS Property of Linear Codes"*,
`arXiv:2108.07651v1`.

## Source & Attribution

- **Title**: *Approximate MDS Property of Linear Codes*
- **Author(s)**: Ghurumuruhan Ganesan
- **Copyright**: Copyright © 2021 Ghurumuruhan Ganesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07651 (`arXiv:2108.07651v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, preliminary lemmas, intermediate estimates, and the main
theorem of `arXiv:2108.07651v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no custom axioms or external assumptions:

1. **Codes, Singleton Bound, and MDS Weight Spectrum (`Section 2`, lines 71–87)**:
   - Nonlinear $(n, k)_q$-codes (`IsNonlinearCode`) and linear $[n, k]_q$-codes (`IsLinearNKCode`)
     over a finite field $\mathbb{F}_q$.
   - The weight spectrum $(A_1, \dots, A_n)$ (`weightSpectrum`), the Singleton bound
     $d_H(\mathcal{C}) \le n - k + 1$ (`hammingMinDist_le_singleton_bound`), and existence of
     $[n, k]_q$-MDS codes for $n \le q$ (`exists_isMDS_isLinearNKCode`).
   - The exact MacWilliams–Sloane weight spectrum formula $\lambda_w$ (`mdsWeightLambda`, Eq. (2.1),
     ``) for $[n, k]_q$-MDS codes:
     `weightDistribution_eq_zero_of_isMDS_of_le` for $1 \le w \le n - k$, and
     `weightDistribution_eq_mdsWeightLambda_of_isMDS` for $1 \le w \le n$.
   - The Ezerman–Grassl–Solé positivity property $\lambda_w > 0$ for $n - k + 1 \le w \le n \le q$
     (`mdsWeightLambda_pos`).

2. **Lemma 1: Mean, Variance, and MDS Comparison (`Section 2`, lines 107–160)**:
   - **Lemma 1(a)** (``, Eq. (2.5) ``, Eq. (2.7) ``,
     Eq. (2.8) ``): for a uniform random $k \times n$ generator matrix
     $\mathbf{G} \in \mathbb{F}_q^{k \times n}$ and the random codeword count $N_w$ at Hamming
     weight $w$,
     $$\mathbb{E}[N_w] = \mu_w := \binom{n}{w} (q - 1)^w \frac{q^k - 1}{q^n}, \qquad
       \mathrm{Var}(N_w) \le (2q + 1)\mu_w,$$
     proved via uniform row-combination fibers and pairwise independence of $\mathbf{x}_1 \mathbf{G}$
     and $\mathbf{x}_2 \mathbf{G}$ whenever $\mathbf{x}_1$ is not a scalar multiple of
     $\mathbf{x}_2$.
   - **Lemma 1(b)** (``, Eq. (2.6) ``, Eq. (2.9)
     ``, Eq. (2.10), Eq. (2.11) ``): paired-term bounds on the
     normalized alternating sum $\theta(w)$ (`mdsWeightTheta`, `mdsWeightPairTerm`) and two-sided
     comparison bounds on $\lambda_w / \mu_w$ (`le_mdsWeightLambda_div_expectedWeightMu`,
     `mul_mdsWeightLambda_div_expectedWeightMu_le_one`,
     `mdsWeightLambda_div_expectedWeightMu_bounds`).

3. **Theorem 1: Approximate MDS Property of Linear Codes (`Section 2`, lines 89–104, 162–222)**:
   - Low-weight expectation bound Eq. (2.12) (``) and Markov union bound
     Eq. (2.13) (``) on the event $F_{\mathrm{low}}$ that no codeword has weight
     $1 \le w \le n - k - \frac{2n}{\log q}$ (`HasNoLowWeightWords`).
   - High-weight expectation lower bound $\mu_w \ge n^5 / 4$ for $w \ge n - k + 5$ (Eq. (2.14),
     ``), Chebyshev concentration bound Eq. (2.15) (``), translation to
     the interval $[\lambda_w(1 - 3n/q),\, \lambda_w(1 + 3n/q)]$ (`HasApproxMDSHighWeights`), and
     combined probability bound Eq. (2.16) (``).
   - Iterative row-independence product formula Eq. (2.19)–(2.20) (``,
     ``) and lower bound Eq. (2.17) (``) for the full-rank generator
     event $F_{\mathrm{full}}$, together with the uniform fiber identity Eq. (2.18)
     (``) relating the fraction $\#\mathcal{Q} / \#\mathcal{P}$ of approximate-MDS
     $[n, k]_q$-codes to $\mathbb{P}(F_{\mathrm{full}} \cap F_{\mathrm{up}} \cap F_{\mathrm{low}}) /
     \mathbb{P}(F_{\mathrm{full}})$.
   - **Theorem 1** (``, Eq. (2.2) ``, Eq. (2.3)
     ``): under the super-linear field-size regime
     $$\frac{1}{\sqrt{\log n}} \le \frac{k(n)}{n} \le 1 - \frac{1}{\sqrt{\log n}}, \qquad
       \frac{q(n)}{n} \longrightarrow \infty,$$
     for all sufficiently large $n$,
     $$\#\mathcal{Q} \ge \#\mathcal{P} \cdot \left(1 - \frac{18 q}{n^2}\right),$$
     together with the asymptotic consequences $n / \log q = o(k)$, $n / q = o(1)$, and
     $\#\mathcal{Q} / \#\mathcal{P} \to 1$ when $q / n^2 = o(1)$.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, lines 71–87, Eq. (2.1) ``, Lemma 1(b) Eq. (2.6) ``, Eq. (2.9)–(2.11) | `Papers/arxiv_2108_07651/MDSWeightSpectrum.lean` | `IsNonlinearCode`, `IsLinearNKCode`, `weightSpectrum`, `hammingMinDist_le_singleton_bound`, `exists_isMDS_isLinearNKCode`, `mdsWeightLambda`, `weightDistribution_eq_mdsWeightLambda_of_isMDS`, `mdsWeightLambda_pos`, `mdsWeightTheta`, `mdsWeightPairTerm`, `mdsWeightLambda_div_bounds`, `expectedWeightMu`, `expectedWeightMu_div_bounds`, `mdsWeightLambda_div_expectedWeightMu_bounds` |
| Section 2, lines 107–140, Lemma 1(a) Eq. (2.5) ``, Eq. (2.7)–(2.8), Eq. (2.17)–(2.20) | `Papers/arxiv_2108_07651/RandomGeneratorCode.lean` | `generatedCode`, `weightShell`, `card_weightShell`, `generatorWeightCount`, `uniformMatrixExpect_generatorWeightCountReal`, `wordEventDelta`, `wordEventBeta`, `uniformMatrixVar_generatorWeightCountReal_le`, `fullRankMatrixFinset`, `uniformMatrixProb_fullRankMatrixFinset`, `one_half_le_uniformMatrixProb_fullRankMatrixFinset`, `linearNKCodeFinset`, `one_sub_uniformMatrixProb_compl_div_le_card_div_card_linearNKCodeFinset` |
| Section 2, lines 90–104, 162–196, Eq. (2.2) ``, Eq. (2.12)–(2.16) | `Papers/arxiv_2108_07651/WeightConcentrationBounds.lean` | `lowWeightThreshold`, `highWeightThreshold`, `HasNoLowWeightWords`, `HasApproxMDSHighWeights`, `IsApproxMDSCode`, `expectedWeightMu_le_four_mul_exp_mul_rpow_mul_div`, `expectedWeightMu_le_of_le_lowWeightThreshold`, `sum_expectedWeightMu_lowWeight_le`, `pow_five_div_four_le_expectedWeightMu`, `chebyshev_ratio_le_four_mul_div_pow_three`, `sum_highWeight_chebyshev_bound_le`, `mdsWeightLambda_approx_of_expectedWeightMu_approx`, `low_and_high_weight_error_sum_le`, `SatisfiesSuperLinearRegime` |
| Section 2, Theorem 1 ``, Eq. (2.3) ``, Eq. (2.13), Eq. (2.15)–(2.16), Eq. (2.18) | `Papers/arxiv_2108_07651/ApproximateMDS.lean` | `approxMDSCodeFinset`, `generatorWeightCount_eq_weightDistribution`, `lowWeightEventFinset`, `highWeightEventFinset`, `generatedCode_mem_approxMDSCodeFinset_of_mem_inter`, `uniformMatrixProb_compl_lowWeightEventFinset_le`, `uniformMatrixProb_abs_generatorWeightCountReal_sub_ge_le`, `uniformMatrixProb_compl_highWeightEventFinset_le`, `one_sub_nine_mul_div_sq_le_uniformMatrixProb_inter`, `card_approxMDSCodeFinset_ge_of_bounds`, `eventually_card_approxMDSCodeFinset_ge`, `tendsto_card_approxMDSCodeFinset_div_atTop_nhds_one`, `exists_superLinearRegime_prime_power_witness` |
