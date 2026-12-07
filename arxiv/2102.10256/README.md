# Generalized Group Testing (`arXiv:2102.10256`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Xiwei Cheng, Sidharth Jaggi, and Qiaoqiao Zhou, *Generalized Group Testing* (`arXiv:2102.10256`, DOI: `10.1109/tit.2022.3218174`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over `Mathlib`, `TauCeti`, and `PaperLib.InformationTheory.Entropy.Conditional`.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjecture 1 (`main_results.tex:216-218`) is formalized as the explicit `Prop` definition `Papers.arxiv_2102_10256.OptimalSampleComplexityConjecture` (`Papers/arxiv_2102_10256/OptimalConjecture.lean`), together with the unconditional converse lower bound (`le_infReqTests_converse`, `le_infReqTests_universal`) and unconditional verifications for classical, threshold, linear, and classical noisy models.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`main.tex` and its `\input` files, `arXiv:2102.10256`) during formalization in Lean 4, together with compiling standard-Lean-axioms counterexamples and sharp amended theorems in [`Papers/arxiv_2102_10256/Estimation.lean`](Papers/arxiv_2102_10256/Estimation.lean).

### 1. Flat-prefix division by zero in Algorithm 2 (Lemma 3, Appendix M; `main_results.tex:223-226`, `estimation_d.tex:200-217`)

- **Compiled statement**: Algorithm 2 (Appendix M, `estimation_d.tex:200-217`) initializes $d_U \gets 2$, queries $\hat{q}^* = \argmin_{\hat{q} \in (0,1)} \frac{1-\hat{q}}{\hat{q}\hat{\Delta}^2}$ and runs $\mathrm{LoM}(\hat{d}, \hat{q}^*, \hat{\varepsilon})$ for $\hat{d} \ge 2$ using the `LoM` sample-count formula $\hat{R} := \lceil 8.32 ((1-\hat{q})/(\hat{q}\hat{\Delta}))^2 \log_2(1/\hat{\varepsilon}) \rceil$ in Appendix M (`estimation_d.tex:132`).
- **Discrepancy**: For a monotone $[0,1]$-valued measurement function with $f(0) < f(d)$ that is flat on $\{0, 1, 2\}$ (for example the threshold test function $f(x) = \mathbf{1}_{x > 2}$ with $d = 3$), at the initial doubling stage $\hat{d} = 2$ we have $f(0) = f(1) = f(2) = 0$, so $\hat{\Delta}(2, \hat{q}) = 0$ for every $\hat{q} \in (0, 1)$ and the `LoM` sample-count formula in Appendix M divides by zero.
- **Counterexample and amended formalization**:
  - Counterexample: `Papers.arxiv_2102_10256.errata_counterexample_algo_est_flat_prefix` (`Papers/arxiv_2102_10256/Estimation.lean`).
  - Subroutine guard (Lemma 20): The `LoM` subroutine error bound (`Estimation.lean`) explicitly includes the local non-degeneracy guard `0 < lomSensitivity f dHat qHat` (corresponding to $\hat{\Delta}(\hat{d}, \hat{q}) > 0$).
  - Amended theorem: `Papers.arxiv_2102_10256.estimateDefectiveCount_correct` adds the minimal non-degeneracy hypothesis $f(0) < f(2)$, ensuring $\hat{\Delta}(\hat{d}, \hat{q}) > 0$ at every stage $\hat{d} \ge 2$.

### 2. Sensitivity-parameter dependence at the initial doubling stage $\hat{d} = 2$ (Lemma 3, Appendix M; `main_results.tex:223-226`, `estimation_d.tex:231-237`)

- **Compiled statement**: The test-count analysis of Algorithm 2 (`estimation_d.tex:231-237`) bounds the per-stage sample count at candidate $\hat{d}$ via $H(f, \hat{d})$ and then concludes that the total number of tests scales as $\mathcal{O}((H(f, d) d)^2 \log d \log((\log n)/\tilde{\varepsilon}))$.
- **Discrepancy**: Because the sensitivity parameter $H(f, \cdot)$ is non-increasing in its second argument, $H(f, \hat{d})$ for small candidates $\hat{d} \in [2, d)$ can be arbitrarily larger than $H(f, d)$ even when $0 = f(0) < f(1) \le f(2) < f(d) = 1$. Specifically, for any $d \ge 3$, $\hat{\varepsilon} \in (0, 1)$, and $M \in \mathbb{R}$, the monotone function $f(0) = 0$, $f(x) = \delta$ for $1 \le x < d$, $f(d) = 1$ (with small $\delta > 0$) satisfies $H(f, d) \le 4$ independently of $M$, yet the initial stage $\hat{d} = 2$ of Algorithm 2 requires strictly more than $M$ tests for every $\hat{q} \in (0, 1)$.
- **Counterexample and amended formalization**:
  - Counterexample: `Papers.arxiv_2102_10256.counterexample_estimation_sensitivity_gap` (`Papers/arxiv_2102_10256/Estimation.lean`).
  - Amended theorems: `Papers.arxiv_2102_10256.estimateDefectiveCount_correct` bounds the total test count of the $d$-independent adaptive stochastic process `algoEstPMF` in terms of $H(f, 2)$, and `Papers.arxiv_2102_10256.estimateDefectiveCount_correct_of_H2_le` recovers the paper's $\mathcal{O}((H(f, d) d)^2 \log(2d) \log((\log n)/\tilde{\varepsilon}))$ bound whenever $H(f, 2) \le C_0 H(f, d)$.

## Source & Attribution

- **Title**: *Generalized Group Testing*
- **Author(s)**: Xiwei Cheng, Sidharth Jaggi, Qiaoqiao Zhou
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2102.10256 (`arXiv:2102.10256v4`); DOI: https://doi.org/10.1109/tit.2022.3218174; IEEE Transactions on Information Theory
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all mathematical definitions, structural parameter relations, sensitivity and concentration functionals, decoding rules, achievability theorems (Theorem 1 parts (a)–(d), including computable rational design approximation and step-counting decoding complexity, plus Remark 2), information-theoretic converse (Theorem 2), upper-to-lower matching analysis (Lemma 11, Proposition 4, Theorem 3 in both ratio and $\mathcal{O}(d^{1+o(1)})$ forms), special-model corollaries (Corollary 1 parts (a)–(c), general noisy Corollary 2, and classical noisy scaling), open Conjecture 1 (`OptimalSampleComplexityConjecture` with `infReqTests`, universal converse lower bound, and unconditional proofs for classical, threshold, linear, and classical noisy models), and adaptive estimation of the defective count (Lemma 20 and Lemma 3 via the $d$-independent adaptive process `algoEstPMF`, plus the two counterexamples documented above). Empirical simulation plots in Section IX (`simulation.tex`, `simu_conjecture.tex`) are outside theorem scope.

## Module Map

- [`Papers/arxiv_2102_10256.lean`](Papers/arxiv_2102_10256/): Umbrella module importing and re-exporting all formalization components.
- [`Defs.lean`](Papers/arxiv_2102_10256/Defs.lean): Measurement functions, noise regimes, Bernoulli design parameters, `optDesignProb`, `intervalBeta`, `sensitivityParam`, `hypergeomTestMean`, `hypergeomTestVar`, `optPoolSize`, `concentrationParam`, decoding rules, finite probability spaces, Remark 3, Remark 4, and Lemma 1.
- [`SensitivityBound.lean`](Papers/arxiv_2102_10256/SensitivityBound.lean): Exact `d = 1` value, monotonicity in `d`, universal bounds (Lemma 2), and fractional-slope test functions (Example 1).
- [`Chernoff.lean`](Papers/arxiv_2102_10256/Chernoff.lean): Multiplicative lower- and upper-tail binomial Chernoff bounds (Fact 1) and finite-sum identities for `Bin(n, p)`.
- [`DecodingError.lean`](Papers/arxiv_2102_10256/DecodingError.lean): Decoding Rule 1 & 2 item-participation concentration, conditional error analyses (Proposition 1, Proposition 2, Lemmas 4–7), and Theorem 1(a) (`bernoulliDecode_error_le`).
- [`SaddlePoint.lean`](Papers/arxiv_2102_10256/SaddlePoint.lean): Non-asymptotic Stirling bounds (Fact 2, Lemma 16) and Bernoulli monomial integral lower bounds (Lemma 17, Lemma 18).
- [`InteriorExistence.lean`](Papers/arxiv_2102_10256/InteriorExistence.lean): Preliminary interior existence (Lemma 12), subinterval lemmas (Lemmas 13–15), and subinterval amortization (Proposition 5).
- [`SensitivityExistence.lean`](Papers/arxiv_2102_10256/SensitivityExistence.lean): Boundary Bernoulli designs (Proposition 6) and unified `H(f)` existence (Proposition 3).
- [`TestComplexity.lean`](Papers/arxiv_2102_10256/TestComplexity.lean): Optimal design localization (Lemma 8), perturbation stability (Lemma 9), grid-search approximation, computable rational bit-cost complexity `approxOptDesignProbRatWithCost` (Theorem 1(c)), and step-counting decoder `bernoulliDecodeWithSteps` (Theorem 1(d)).
- [`MainTheorem.lean`](Papers/arxiv_2102_10256/MainTheorem.lean): Combined four-part Theorem 1 (`thm_main`, `thm_main_computable_design`) and universal/power-linear test-count upper bounds (Remark 2).
- [`Converse.lean`](Papers/arxiv_2102_10256/Converse.lean): Logarithmic and binary-entropy bounds (Lemma 19, Lemma 10) and information-theoretic converse (Theorem 2).
- [`Matching.lean`](Papers/arxiv_2102_10256/Matching.lean): Hypergeometric moment identities, discrete-derivative bound (Lemma 11), interval amortization (Proposition 4), and upper-to-lower matching (Theorem 3 in ratio and $\mathcal{O}(d^{1+o(1)})$ forms).
- [`SpecialCases.lean`](Papers/arxiv_2102_10256/SpecialCases.lean): Exact parameters and sparse-regime sample complexity for classical, threshold, linear (Corollary 1), general uniformly noisy (Corollary 2), and classical noisy models.
- [`OptimalConjecture.lean`](Papers/arxiv_2102_10256/OptimalConjecture.lean): Infimum test count `infReqTests`, open Conjecture 1 (`OptimalSampleComplexityConjecture`), universal converse lower bound, unconditional special-case proofs, and joint intended-domain non-vacuity witnesses.
- [`Estimation.lean`](Papers/arxiv_2102_10256/Estimation.lean): Subroutine `LoM` (Algorithm 1), exact Bernoulli-to-Binomial distributional bridge, error bound (Lemma 20), `d`-independent adaptive stochastic process `algoEstPMF` (Algorithm 2, Lemma 3), and compiling counterexamples for the two discrepancies in `estimation_d.tex`.
