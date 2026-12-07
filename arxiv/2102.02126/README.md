# On the Sample Complexity of solving LWE using BKW-Style Algorithms (`arXiv:2102.02126`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, BKW reduction combinatorics, rounded Gaussian Fourier analysis, FFT and pruned FFT sample complexity theorems, and high-noise distinguisher optimality equivalence in *On the Sample Complexity of solving LWE using BKW-Style Algorithms* (`arXiv:2102.02126`).

**Scope:** All mathematical definitions, exact algebraic identities, BKW/LF1/LF2/amplification combinatorial bounds, Poisson summation and cosine-bias lower bounds for the rounded Gaussian distribution $\bar{\Psi}_{\sigma, q}$, Hoeffding sample complexity upper bounds for the full FFT (`eq:SamplesTheory`) and pruned FFT (`eq:SamplesLimHypTheory`) distinguishers, theoretical gain-ratio comparisons, and high-noise equivalence of the optimal LLR and FFT distinguishers (Appendix A) are formally proved with zero `sorry` under standard Lean axioms. The empirical FBBL Monte-Carlo simulation measurements, plots, and run counts in Section 5 (`Figures 1–2`) and Appendix B (`sec:SimulationDetails`) are experimental data and are not formalized as theorems, although the theoretical comparison ratios between `eq:SamplesTheory` and `eq:SamplesLimHypTheory` and their monotonicity in $q$ and $d$ are proved formally.

## Source & Attribution

- **Title**: *On the Sample Complexity of solving LWE using BKW-Style Algorithms*
- **Author(s)**: Qian Guo, Erik Mårtensson, Paul Stankovski Wagner
- **Copyright**: Copyright © 2021 Qian Guo, Erik Mårtensson, Paul Stankovski Wagner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.02126 (`arXiv:2102.02126v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2102_02126` and are exported via `Papers/arxiv_2102_02126.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2102_02126/Defs.lean` | Search LWE sample/matrix definitions (`eq:LWE`, `eq:LWEMatrix`), `lweSamplePMF`/`lweSamplesPMF`, rounded Gaussian probability mass function $\bar{\Psi}_{\sigma, q}$, discrete BKW noise convolutions, and LLR/FFT/pruned-FFT distinguisher definitions. |
| `Papers/arxiv_2102_02126/BKW.lean` | Plain BKW sample addition/subtraction and prefix cancellation, Gaussian variance doubling ($2^t \sigma^2$), exact nonzero sign-category count $(q^b - 1)/2$, LF1 shrinkage, deterministic LF2 threshold $3(q^b - 1)/2$, triple sample amplification ($4\binom{m}{3}$, variance $3\sigma^2$), and exact hypothesis counts $q^k$ and $(2d + 1)^k$. |
| `Papers/arxiv_2102_02126/RoundedGaussianFourier.lean` | Pointwise periodized Gaussian Poisson summation, exact Fourier series of $q \cdot \Pr_{\bar{\Psi}_{\sigma, q}}(e)$, strict cosine-bias lower bound $\frac{q}{\pi}\sin(\frac{\pi}{q}) e^{-2\pi^2\sigma^2/q^2} < \mathbb{E}[\cos(2\pi e / q)]$, $2^t$-power multiplicativity under BKW convolutions, and quantitative/uniform high-noise cosine approximation of $\log(q \cdot \Pr_{\bar{\Psi}_{\sigma, q}}(e))$. |
| `Papers/arxiv_2102_02126/Distinguishers.lean` | Exact LLR and FFT identities (`eq:LLR`, `eq:LLRsum`, `eq:FFT`, `eq:FFTsum`, `eq:FFTsumRealPart`), bridge to `ZMod.dft`, Hoeffding sample complexity theorems (`eq:SamplesTheory`, `eq:SamplesLimHypTheory`), sample/time complexity improvements and gain-ratio monotonicity, high-noise LLR/FFT optimality equivalence (Appendix A), and concrete non-vacuity witnesses. |
| `Papers/arxiv_2102_02126.lean` | Root umbrella module re-exporting all submodules. |

## Paper-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Definition 1, `eq:LWE`, `eq:LWEMatrix` (§2.1, L169–183) | `IsLWESample`, `lweSampleMatrix`, `isLWESample_iff_matrixForm`, `isLWESample_iff_mulVec`, `isLWESample_iff_publicMatrix_colZero` |
| Rounded Gaussian $\bar{\Psi}_{\sigma, q}$ (§2.2, L185–193) | `roundedGaussianIntervalProb`, `roundedGaussianProb`, `roundedGaussianPMF`, `roundedGaussianProb_neg`, `sum_roundedGaussianProb_eq_one` |
| Plain BKW reduction & variance $2^t \sigma^2$ (§3.1, L205–215) | `isLWESample_sub`, `isLWESample_add`, `bkw_sub_cancels_prefix`, `bkw_add_cancels_prefix`, `isLWESample_prefix_zero_reduces`, `iteratedGaussianConv_eq` |
| LF1 & LF2 combinatorics (§3.1.1, L216–222) | `card_bkwNonzeroCategories`, `lf1OutputCount_add_nonempty`, `lf1OutputCount_ge`, `lf2OutputCount_ge_sum`, `lf2OutputCount_bkwCategories_ge` |
| Triple sample amplification (§3.1.2, L223–225) | `card_amplifiedTriples`, `isLWESample_triple`, `gaussianReal_triple_conv` |
| Hypothesis testing & counts (§3.2, §4.1, `eq:LWEDistinguish`) | `lweDistinguish_iff`, `card_fullHypotheses`, `card_prunedCoord`, `card_prunedHypotheses` |
| Optimal LLR distinguisher (`eq:LLR`, `eq:LLRsum`, §4.1 & App. A) | `llrDistinguisherScore`, `llrDistinguisherScore_eq_sum_mul_card`, `llrDistinguisherScore_eq_sum_samples`, `llrDistinguisherScore_le_iff_likelihood_le` |
| FFT distinguisher (`eq:f`, `eq:FFT`, `eq:FFTsum`, `eq:FFTsumRealPart`) | `fftSampleTable`, `fftDistinguisher`, `fftDistinguisher_eq_sum_neg_sub`, `fftDistinguisher_eq_sum_err`, `fftDistinguisher_re_eq_sum_cos`, `fftDistinguisher_one_eq_zmod_dft` |
| Full FFT sample complexity (`eq:SamplesTheory`, §4.2, L342–349) | `fftBiasLowerBound_lt_fftCosineBias`, `fftBiasLowerBound_pow_le_iteratedAddPMF`, `fft_distinguisher_sample_complexity`, `log_pow_div_le_mul_log_div` |
| Pruned FFT sample & time complexity (`eq:FFTComplexityPruned`, `eq:SamplesLimHypTheory`, §4.3, L351–366) | `pruned_fft_distinguisher_sample_complexity`, `prunedFFTSampleComplexityBound_lt_fftSampleComplexityBound`, `prunedFFTTimeCost_lt_fftTimeCost` |
| Theoretical gain ratios (§5.1–5.2, L397, L450) | `fftSampleComplexityBound_div_pruned`, `pruned_gain_ratio_lt_of_q_lt`, `pruned_gain_ratio_lt_of_d_lt` |
| High-noise LLR/FFT optimality equivalence (App. A, L588–634) | `mul_roundedGaussianProb_eq_tsum_fourier`, `abs_log_mul_roundedGaussianProb_sub_cos_le`, `exists_sigma_abs_normalized_log_sub_cos_le`, `affine_cosine_maximizer_iff_fft_maximizer`, `llr_and_fft_same_maximizer_of_margin`, `llr_distinguisher_agrees_with_fft_high_noise` |
| Joint non-vacuity witnesses | `witness_pruned_fft_nonvacuous`, `witness_llr_fft_equivalence_nonvacuous` |

## Upstream Reuse

The formalization builds directly on canonical upstream carriers and theorems from `Mathlib` and `cslib-frontier`:

- `Cslib.Crypto.LWE.publicMatrix` (`CslibFrontier.Crypto.Computational.LWE.Basic`) for the LWE matrix-form bridge.
- `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.pi_sum_le_mean_sub`, and `Cslib.Probability.PMF.pi_sum_ge_mean_add` (`CslibFrontier.Probability.Product`, `CslibFrontier.Probability.Concentration`) for finite product PMFs and Hoeffding tail bounds.
- `ProbabilityTheory.gaussianPDFReal`, `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.gaussianReal_conv_gaussianReal`, `Complex.tsum_exp_neg_quadratic`, `ZMod.stdAddChar`, `ZMod.dft`, and `ZMod.valMinAbs` (`Mathlib`).

## Formalization Notes

- **Maximization vs. minimization wording in Appendix A (`main.tex:633`, `arXiv:2102.02126`)**: Line 633 of Appendix A concludes that both distinguishers pick the guess that "minimizes a sum of cosine functions", whereas Sections 4.1 (`main.tex:270`), 4.2 (`main.tex:310`), and Appendix A (`main.tex:605`) specify *maximizing* `eq:LLR` and `eq:FFTsumRealPart`. Since `fftBiasLowerBound σ q > 0` for `q ≥ 2`, the leading cosine coefficient `2 c₁(σ_f, q)` of `log(q · Pr_{Ψ̄_{σ_f, q}}(e))` is positive and `e = 0` strictly maximizes `(ZMod.stdAddChar e).re` (`Papers.arxiv_2102_02126.stdAddChar_re_lt_one_of_ne_zero`). Both `llr_and_fft_same_maximizer_of_margin` and `llr_distinguisher_agrees_with_fft_high_noise` are accordingly formulated in terms of maximization.
- **Exact discrete BKW convolution without Gaussian-sum heuristic**: Section 2.2 (`main.tex:192`) mentions the heuristic approximation $\bar{\Psi}_{\sigma_1, q} + \bar{\Psi}_{\sigma_2, q} \approx \bar{\Psi}_{\sqrt{\sigma_1^2 + \sigma_2^2}, q}$. Using exact Poisson summation for $\bar{\Psi}_{\sigma, q}$, we prove unconditionally (`fftBiasLowerBound_lt_fftCosineBias`) that $\mathbb{E}_{e \sim \bar{\Psi}_{\sigma, q}}[\cos(2\pi e/q)] > \frac{q}{\pi}\sin(\frac{\pi}{q}) e^{-2\pi^2\sigma^2/q^2}$ for all $q \ge 3$ and $\sigma > 0$, so `fft_distinguisher_sample_complexity` and `pruned_fft_distinguisher_sample_complexity` hold rigorously for the exact $2^t$-fold discrete BKW convolution `iteratedAddPMF t (roundedGaussianPMF σ hσ q)` without invoking any approximation heuristic.
- **Modulus generality**: Definition 1 (`main.tex:171`) states LWE for odd prime $q$, while the Fourier/Poisson analysis, Hoeffding sample complexity bounds, and high-noise LLR/FFT agreement hold for every integer modulus $q \ge 3$ (and the LF1/LF2 category counts hold for every odd $q$). The theorems are stated at this natural generality, which immediately specializes to every odd prime $q$.
