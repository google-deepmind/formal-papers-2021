# Entropy and the Discrete Central Limit Theorem (`arXiv:2106.00514`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lampros Gavalakis and Ioannis Kontoyiannis, *"Entropy and the discrete central limit theorem"* (`arXiv:2106.00514`; published in *Stochastic Processes and their Applications*, DOI `10.1016/j.spa.2023.104294`).

## Formalization Notes

The main theorems of Lampros Gavalakis and Ioannis Kontoyiannis, *"Entropy and the discrete central limit theorem"* (`arXiv:2106.00514`), hold as stated and are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two remarks in the compiled source (`main.tex`) require refinement as recorded below, with compiling Lean counterexamples and amended statements.

---

### 1. Total-Variation Distance Between Discrete Lattice Sums and Continuous Gaussians

- **Source location**: `main.tex`, Introduction, lines 1277–1282 (`arXiv:2106.00514`).
- **Note**: For zero-mean i.i.d. lattice random variables $X_i$ with maximal span $h > 0$ and finite variance $\sigma^2 > 0$, let $\hat{S}_n = n^{-1/2} \sum_{i=1}^n X_i$, let $Z_n$ be the Gaussian $N(0, \sigma^2)$ quantized onto the lattice $\{\sqrt{n}a + k h / \sqrt{n} : k \in \mathbb{Z}\}$, and let $Z \sim N(0, \sigma^2)$. The text writes
  $$\|\hat{S}_n - Z\|_{\mathrm{TV}} \leq \sqrt{\frac{1}{2} D(\hat{S}_n)} + \|Z_n - Z\|_{\mathrm{TV}} \to 0 \qquad \text{as } n \to \infty,$$
  stating that $\|Z_n - Z\|_{\mathrm{TV}} \to 0$. However, $\hat{S}_n$ and $Z_n$ are discrete random variables supported on a countable lattice, whereas $Z \sim N(0, \sigma^2)$ is absolutely continuous with respect to Lebesgue measure. Because any countable subset of $\mathbb{R}$ has Lebesgue measure zero, the laws of $\hat{S}_n$ and $Z_n$ are mutually singular with the law of $Z$, so $\|\hat{S}_n - Z\|_{\mathrm{TV}} = \|Z_n - Z\|_{\mathrm{TV}} = 1$ for every $n \geq 1$.
- **Lean counterexample**:
  - `Papers.arxiv_2106_00514.probTvDist_of_isRealLatticeLaw_gaussianReal` (`Papers/arxiv_2106_00514/QuantizedGaussian.lean`, lines 998–1004) proves `probTvDist μ (gaussianReal m v) = 1` for every real lattice probability measure `μ` and every non-degenerate Gaussian `N(m, v)` (`v ≠ 0`).
  - `Papers.arxiv_2106_00514.probTvDist_quantizedGaussian_gaussianReal_eq_one` (`Papers/arxiv_2106_00514/QuantizedGaussian.lean`, lines 1009–1013) specializes this to `quantizedGaussianMeasure a h m v`, proving `probTvDist (quantizedGaussianMeasure a h m v) (gaussianReal m v) = 1` for all `h > 0` and `v ≠ 0`.
- **Amended statements**:
  1. Comparing the discrete distributions directly on the lattice avoids the singularity and yields $\|\hat{S}_n - Z_n\|_{\mathrm{TV}} \to 0$ (matching lines 1283–1286 of the source), formalized as `Papers.arxiv_2106_00514.tendsto_probTvDist_quantizedGaussian` (`Papers/arxiv_2106_00514/EntropicCLT.lean`).
  2. Smoothing $\hat{S}_n$ by adding an independent uniform dither $(h / \sqrt{n}) U$ with $U \sim \mathrm{Unif}(-1/2, 1/2)$ restores absolute continuity and gives total-variation convergence $\|\hat{S}_n + (h / \sqrt{n}) U - Z\|_{\mathrm{TV}} \to 0$, formalized as `Papers.arxiv_2106_00514.tendsto_probTvDist_dithered_gaussianReal` (`Papers/arxiv_2106_00514/EntropicCLT.lean`).

---

### 2. Single-Step Positivity of the Bernoulli Part Parameter `q`

- **Source location**: `main.tex`, Section 4 (``), equation `(qpositive)`, lines 2123–2128 (`arXiv:2106.00514`).
- **Note**: For an integer-valued random variable $X$ with probability mass function $p$ on $\mathbb{Z}$ and maximal lattice span $h = 1$, the single-step Bernoulli part decomposition writes $X \stackrel{d}{=} V + W B$ with $W \sim \mathrm{Bern}(q)$ and $B \sim \mathrm{Bern}(1/2)$ independent of $(V, W)$, where
  $$q := \sum_{k \in \mathbb{Z}} \min\{p(k), p(k+1)\} > 0,$$
  and states that $q > 0$ follows from maximal span $1$. However, maximal span $1$ only means $\gcd\{k - j : p(j) > 0,\, p(k) > 0\} = 1$, which does not require two consecutive integers $k$ and $k + 1$ to both carry positive probability.
- **Lean counterexample**:
  - `Papers.arxiv_2106_00514.unifZeroTwoFive` (`Papers/arxiv_2106_00514/BernoulliPart.lean`, lines 676–678) defines the uniform distribution on $\{0, 2, 5\} \subset \mathbb{Z}$.
  - `Papers.arxiv_2106_00514.hasMaximalLatticeSpan_unifZeroTwoFive` (`Papers/arxiv_2106_00514/BernoulliPart.lean`, lines 719–737) proves `HasMaximalLatticeSpan unifZeroTwoFive 1` (since $\gcd(2 - 0, 5 - 0) = 1$), yet `Papers.arxiv_2106_00514.bernoulliPartParam_unifZeroTwoFive_eq_zero` (`Papers/arxiv_2106_00514/BernoulliPart.lean`, lines 741–754) proves `bernoulliPartParam unifZeroTwoFive 0 = 0`.
- **Formalized statement**:
  - Passing from a single variable $X_1$ to a finite i.i.d. partial sum $S_m = X_1 + \cdots + X_m$ for a sufficiently large block length $m \geq 1$ guarantees two adjacent lattice atoms of positive mass and therefore strict positivity $q^{(m)} > 0$: formalized as `Papers.arxiv_2106_00514.exists_block_bernoulliPartParam_pos` (`Papers/arxiv_2106_00514/BernoulliPart.lean`, lines 758–779).
  - Grouping $n = r m + s$ ($0 \leq s < m$) and applying the single-step decomposition to blocks of length $m$ proves Lemma `Sndecomp` (`Papers.arxiv_2106_00514.lemma_sndecomp`) and Theorem `thm:entropycD` (`Papers.arxiv_2106_00514.entropy_convergence`) unconditionally for every i.i.d. lattice sequence with maximal span $1$.

## Source & Attribution

- **Title**: *Entropy and the discrete central limit theorem*
- **Author(s)**: Lampros Gavalakis, Ioannis Kontoyiannis
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2106.00514 (`arXiv:2106.00514v1`); DOI: https://doi.org/10.1016/j.spa.2023.104294; Stochastic Processes and their Applications
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate lemmas, propositions, theorems, and corollaries in `Papers/arxiv_2106_00514/` live inside `namespace Papers.arxiv_2106_00514` and are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- General reusable infrastructure on lattice span, uniform dithering, Shannon entropy of lattice laws, and Barron's integral de Bruijn identity for Gaussian-smoothed measures is factored into the paper-independent `PaperLib` modules `PaperLib.InformationTheory.Entropy.LatticeDither` and `PaperLib.InformationTheory.Entropy.GaussianChannel`, also proved under standard Lean axioms.
- Two remarks in the compiled source (`main.tex`, lines 1277–1282 and lines 2123–2128) require minor mathematical refinements; both are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Correspondence

| Source section / label (`main.tex`) | Lean module | Key declarations (`Papers.arxiv_2106_00514`) |
|:--- |:--- |:--- |
| Introduction: quantized Gaussian `D(Y)` (``, L1238–1243) | `QuantizedGaussian.lean` | `latticeFloor`, `quantizedGaussianMeasure`, `discreteGaussianKLDiv`, `discreteGaussianKLDiv_map_add_const`, `discreteGaussianKLDiv_map_const_mul` |
| Introduction: Pinsker TV remarks (L1270–1286) | `QuantizedGaussian.lean`, `EntropicCLT.lean` | `probTvDist_quantizedGaussian_le`, `probTvDist_quantizedGaussian_gaussianReal_eq_one`, `tendsto_probTvDist_quantizedGaussian`, `tendsto_probTvDist_dithered_gaussianReal` |
| Section 2 (``): solidarity theorem (``, L1498–1577) & discrete max-entropy (``, L1583–1589) | `QuantizedGaussian.lean` | `abs_toReal_discreteGaussianKLDiv_sub_entropy_deficit_le`, `discreteDH_bound`, `discreteDH_isBigO`, `entropyupperbound` |
| Section 2: uniform dithering (``, ``, ``, L1597–1699) | `QuantizedGaussian.lean` | `shannonEntropyRV_sum_sub_log_eq_diffEntropy_dither`, `entropyupperboundbyuni`, `discretecontinuousD_bound`, `discretecontinuousD_isBigO`, `exists_hasMaximalLatticeSpan_of_isRealLatticeLaw_of_variance_pos` |
| Section 3 (``): symmetric binomial entropy (``, ``, ``, L1756–1857) | `BinomialSmoothing.lean`, `EntropicCLT.lean` | `symmBernoulliMeasure`, `symmBinomialMeasure`, `feller_symmBinomial_bound`, `demoivreentropy`, `demoivreentropy_rv`, `discreteGaussianKLDiv_symmBinomial_le`, `discreteGaussianKLDiv_symmBinomial_rv_le` |
| Section 3: Bernoulli smoothing theorem (``, L1894–2080) | `BinomialSmoothing.lean` | `hasMaximalLatticeSpan_conv_symmBernoulliMeasure`, `bernsmooth_of_hasLatticeSpan`, `bernsmooth`, `bernsmooth_measure`, `bernsmooth_of_law_conv_symmBernoulli` |
| Section 4 (``): single-step Bernoulli part & `(qpositive)` (`L2098`–`L2128`) | `BernoulliPart.lean` | `bernoulliPartParam`, `bernoulliPartWeight`, `bernoulliPartJoint`, `bernoulliPartJoint_map_add_bern`, `unifZeroTwoFive`, `hasMaximalLatticeSpan_unifZeroTwoFive`, `bernoulliPartParam_unifZeroTwoFive_eq_zero`, `exists_block_bernoulliPartParam_pos` |
| Section 4: asymptotic Bernoulli step (``, ``, ``, L2136–2216) | `BernoulliPart.lean` | `cond_prod_snd_true_map_add_bern`, `variance_cond_prod_snd_true_eq_add_quarter`, `hasLatticeSpan_cond_snd_true_map_fst`, `lemma_sndecomp` |
| Section 1 & Section 4: Entropy convergence (``, ``, L1188–1199, 2224–2337) | `EntropicCLT.lean` | `entropy_convergence`, `entropy_convergence_symmBernoulli` |
| Section 1: Discrete entropic CLT (``, ``, L1258–1268) | `EntropicCLT.lean` | `discrete_entropic_clt`, `discrete_entropic_clt_ennreal`, `discrete_entropic_clt_of_isRealLatticeLaw`, `discrete_entropic_clt_unifZeroTwoFive` |
