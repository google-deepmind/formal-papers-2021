# Rényi Differential Privacy of the Subsampled Shuffle Model in Distributed Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Antonious M. Girgis, Deepesh Data, and Suhas Diggavi**, *Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed Learning*, `arXiv:2107.08763v1` (2021).

## Formalization Notes

The notes below record mathematical discrepancies encountered in the compiled LaTeX source of **Antonious M. Girgis, Deepesh Data, and Suhas Diggavi**, *Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed Learning*, `arXiv:2107.08763v1` (2021), along with the compiling Lean 4 counterexamples on intended-domain carriers in `Papers/arxiv_2107_08763/Errata.lean` and the amended statements proved in this formalization.

---

### 1. Lemma 1 (`lem:RDP_DP`, `preliminaries.tex:46–51`)

- **Compiled source location (`arXiv:2107.08763v1`)**:
  Lemma 1 (`preliminaries.tex:46–51`) states that for any $(\lambda, \varepsilon(\lambda))$-RDP mechanism $\mathcal{M}$ and any $\delta > 0$, taking $\varepsilon = \inf_{\lambda > 1} \left\{\varepsilon(\lambda) + \frac{\log(1/\delta) + (\lambda - 1)\log(1 - 1/\lambda) - \log \lambda}{\lambda - 1}\right\}$ guarantees $(\varepsilon, \delta)$-DP.
- **Note**:
  When $\delta \ge 1$ and $\varepsilon(\lambda) \equiv 0$ (e.g., for an input-independent mechanism), $\frac{\log(1/\delta) + (\lambda - 1)\log(1 - 1/\lambda) - \log \lambda}{\lambda - 1} \to -\infty$ as $\lambda \to 1^+$, so the unconstrained infimum over $\lambda > 1$ is unbounded below (and in real arithmetic `Real.sInf` on an unbounded-below set defaults to `0`). Standard $(\varepsilon, \delta)$-DP conversion requires $0 < \delta < 1$, under which the objective is bounded below by $\log(1 - \delta)$ whenever $\varepsilon(\lambda) \ge 0$.
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2107_08763.not_bddBelow_rdpToDpEps_of_one_le_delta` (`Errata.lean`): proves `¬ BddBelow ((fun lam ↦ rdpToDpEps lam 0 delta) '' Set.Ioi 1)` for every $\delta \ge 1$.
- **Amended theorems**:
  - `Papers.arxiv_2107_08763.bddBelow_rdpToDpEps_Ioi` and `Papers.arxiv_2107_08763.isCentralDP_of_isRenyiDP` (`RdpToDp.lean`): certify boundedness below and optimal $(\varepsilon, \delta)$-DP under $0 < \delta < 1$, while `isCentralDP_of_isRenyiDP_at` and `cldpSgd_privacy_and_convergence` (optimizing over integer $\lambda \ge 2$) hold for all $\delta > 0$.

---

### 2. Theorem 2 (`thm:lower_bound`, `main_results.tex:31–38`) and Mixture Weights (`app_lower_bound.tex:12`)

- **Compiled source location (`arXiv:2107.08763v1`)**:
  1. `main_results.tex:6` introduces $\mathcal{M}(\mathcal{D})$ for *"an arbitrary $\epsilon_0$-LDP mechanism $\mathcal{R}$"*, and Theorem 2 (`thm:lower_bound`, `main_results.tex:31–38`) states without existential qualification on $\mathcal{R}$ that for any $n \in \mathbb{N}$, $k \le n$, $\epsilon_0 \ge 0$, and integer $\lambda \ge 2$, the RDP $\epsilon(\lambda)$ of $\mathcal{M}$ is lower-bounded by
     $$\epsilon(\lambda) \ge \frac{1}{\lambda - 1}\log\!\left(1 + \binom{\lambda}{2}\gamma^2\frac{(e^{\epsilon_0} - 1)^2}{k e^{\epsilon_0}} + \sum_{j=3}^{\lambda} \binom{\lambda}{j}\gamma^j \left(\frac{e^{2\epsilon_0} - 1}{k e^{\epsilon_0}}\right)^j \mathbb{E}\!\left[\left(m - \frac{k}{e^{\epsilon_0} + 1}\right)^j\right]\right).$$
  2. In Section 7 (`app_lower_bound.tex:12`), for the binary randomized response mechanism (2RR) on neighboring datasets $\mathcal{D} = (0, \dots, 0)$ and $\mathcal{D}' = (0, \dots, 0, 1)$, the output distribution on $\mathcal{D}'$ is written as
     $$\mathcal{M}(\mathcal{D}')(m) = (1 - \gamma)\mu_1(m) + \gamma\mu_0(m).$$
- **Note**:
  1. Under the universal reading over all $\epsilon_0$-LDP mechanisms $\mathcal{R}$, any input-independent $\epsilon_0$-LDP mechanism (such as uniform output $\mathcal{R}(x)(b) = 1/B$) induces identical output distributions on all datasets and therefore satisfies $(\lambda, 0)$-RDP, whereas the right-hand side of Theorem 2 is strictly positive for $\epsilon_0 > 0$ (e.g., at $\lambda = 2$, where the $j \ge 3$ sum is empty). As Section 7 (`app_lower_bound.tex:2`) makes clear, Theorem 2 is an existential worst-case lower bound witnessed by binary randomized response on $\{0, 1\}$ and a specific adjacent dataset pair.
  2. In `app_lower_bound.tex:12`, the mixture weights $\gamma = k/n$ and $1 - \gamma$ are transposed: when sampling $k$ clients without replacement from $n$ clients containing a single `1`, the `1` is included with probability $\binom{n-1}{k-1}/\binom{n}{k} = k/n = \gamma$ (inducing $\mu_1$) and excluded with probability $1 - \gamma$ (inducing $\mu_0$). Line 25 immediately uses the intended $(1 - \gamma)\mu_0(m) + \gamma\mu_1(m) = \mu_0(m)(1 + \gamma(\frac{\mu_1(m)}{\mu_0(m)} - 1))$, whereas at $k = n = 1$ ($\gamma = 1$) line 12 evaluates to $\mu_0(m)$ instead of $\mu_1(m)$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2107_08763.counterexample_thm_lower_bound_universal` (`Errata.lean`): exhibits a $1$-LDP discrete Markov kernel on `Bool → Fin 2` ($n = 2, k = 1, \epsilon_0 = 1, \lambda = 2$) whose subsampled shuffle mechanism satisfies $(2, 0)$-RDP while `generalLowerBound 2 1 1 2 > 0`.
  - `Papers.arxiv_2107_08763.counterexample_app_lower_bound_swapped_mixture` (`Errata.lean`): proves on `rr2Kernel 1` at $n = k = 1$ ($\gamma = 1$) and $m = 1$ that `subsampledShuffleMech 1 1 (rr2Kernel 1) D' h₁` equals $(1 - \gamma)\mu_0(1) + \gamma\mu_1(1)$ and does not equal $(1 - \gamma)\mu_1(1) + \gamma\mu_0(1)$.
- **Formalized statement**:
  - `Papers.arxiv_2107_08763.exists_subsampledShuffleMech_rdp_ge` (`UpperLowerBounds.lean`): proves that for all $1 \le k \le n$, $\epsilon_0 \ge 0$, and integer $\lambda \ge 2$, the $\epsilon_0$-LDP binary randomized response mechanism `rr2Kernel ε₀` and adjacent datasets $\mathcal{D}, \mathcal{D}' \in \{0, 1\}^n$ achieve exact Rényi divergence $D_\lambda(\mathcal{M}(\mathcal{D}') \Vert \mathcal{M}(\mathcal{D})) = \mathrm{generalLowerBound}(n, k, \epsilon_0, \lambda)$, so every valid $(\lambda, \epsilon)$-RDP parameter $\epsilon$ of $\mathcal{M}$ satisfies $\epsilon \ge \mathrm{generalLowerBound}(n, k, \epsilon_0, \lambda)$.

---

### 3. Lemma 8 (`lem:2nd-moment-bound`, `app_optimization_performance.tex:11–28`, Section 8)

- **Compiled source location (`arXiv:2107.08763v1`)**:
  1. Lemma 8 (`app_optimization_performance.tex:11–17`, Section 8) states under the general randomizer setup of Section 3 (`main_results.tex:40–44`, Conditions (i)–(iv) with variance function $G_p^2$) that
     $$\mathbb{E}\|\overline{\mathbf{g}}_t\|_2^2 \le L^2 \max\{d^{1 - 2/p}, 1\}\left(1 + \frac{cd}{qn}\left(\frac{e^{\epsilon_0} + 1}{e^{\epsilon_0} - 1}\right)^2\right),$$
     with $c = 4$ for $p \in \{1, \infty\}$, $c = 14$ for $p \notin \{1, \infty\}$, and an undeclared symbol $q$.
  2. In the proof of Lemma 8 (`app_optimization_performance.tex:22–25`), after decomposing $\mathbb{E}\|\overline{\mathbf{g}}_t\|_2^2 = \|\mathbb{E}[\overline{\mathbf{g}}_t]\|_2^2 + \mathbb{E}\|\overline{\mathbf{g}}_t - \mathbb{E}[\overline{\mathbf{g}}_t]\|_2^2$ and bounding $\|\mathbb{E}[\overline{\mathbf{g}}_t]\|_2^2 \le \max\{d^{1 - 2/p}, 1\} L^2$ in step `(a)`, step `(b)` (`app_optimization_performance.tex:24`) asserts
     $$\mathbb{E}\|\overline{\mathbf{g}}_t - \mathbb{E}[\overline{\mathbf{g}}_t]\|_2^2 \le \frac{G_p(L)^2}{k}$$
     before concluding $\mathbb{E}\|\overline{\mathbf{g}}_t\|_2^2 \le \max\{d^{1 - 2/p}, 1\} L^2 + \frac{G_p^2(L)}{\gamma n}$ in line 25 (used in Theorem 3, `main_results.tex:58`).
- **Note**:
  1. The display in line 14 is an unedited specialization to specific randomizers from prior work (with $q$ left over for $\gamma = k/n$ and singular at $\epsilon_0 = 0$) rather than the general bound in terms of $G_p^2(L)$ derived in line 25 and cited in line 37. Because Conditions (i)–(iv) only require $\mathcal{R}_p$ to be unbiased and $\epsilon_0$-LDP with some finite variance bound $G_p^2(L)$, a valid randomizer can have $G_p^2(L)$ larger than the hardcoded expression in line 14.
  2. Even in the proof of line 25, step `(b)` overlooks the subsampling variance across distinct client gradients when $1 \le k < n$: by the law of total variance,
     $$\mathbb{E}\|\overline{\mathbf{g}}_t - \nabla F(\theta_t)\|_2^2 = \mathbb{E}_{\mathcal{U}_t}\!\left\|\frac{1}{k}\sum_{i \in \mathcal{U}_t} \mathbf{g}_t(d_i) - \nabla F(\theta_t)\right\|_2^2 + \mathbb{E}_{\mathcal{U}_t}\!\left[\frac{1}{k^2}\sum_{i \in \mathcal{U}_t} \mathbb{E}_{\mathcal{R}_p}\|\mathcal{R}_p(\mathbf{g}_t(d_i)) - \mathbf{g}_t(d_i)\|_2^2\right].$$
     When $\mathcal{R}_p$ has constant conditional variance $G_p^2(L)$ across $\mathcal{B}_p^d(L)$ (so $G_p^2(L)$ equals the exact supremum $\sup_{\mathbf{x} \in \mathcal{B}_p^d(L)} \mathbb{E}\|\mathcal{R}_p(\mathbf{x}) - \mathbf{x}\|_2^2$) and client gradients are heterogeneous with $\nabla F(\theta_t) = 0$, the first term is strictly positive for $k < n$, making $\mathbb{E}\|\overline{\mathbf{g}}_t - \nabla F(\theta_t)\|_2^2 > G_p^2(L)/k$. Crucially, line 25 itself **remains valid** by conditioning on each sampled subset $\mathcal{U}_t$ first: for every fixed $k$-subset $\mathcal{U}_t$, $\|\frac{1}{k}\sum_{i \in \mathcal{U}_t} \mathbf{g}_t(d_i)\|_2^2 \le \max\{d^{1 - 2/p}, 1\} L^2$ and the conditional $\mathcal{R}_p$-variance is at most $G_p^2(L)/k$, whose expectation over $\mathcal{U}_t$ yields $\max\{d^{1 - 2/p}, 1\} L^2 + G_p^2(L)/(\gamma n)$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2107_08763.counterexample_lemma8_hardcoded_bound` (`Errata.lean`): constructs a $1$-LDP unbiased bounded-variance randomizer on $\mathcal{B}_2^1(1)$ ($d = 1, p = 2, L = 1, n = 2, k = 1, \epsilon_0 = 1$) violating line 14 under $q = \gamma = k/n$.
  - `Papers.arxiv_2107_08763.counterexample_lemma8_step_b_variance` (`Errata.lean`): constructs the 3-message $1$-LDP unbiased randomizer `threePointLdpKernel` on $\mathcal{B}_2^1(1)$ whose conditional variance is identically $8$ at every point of $\mathcal{B}_2^1(1)$ (so its exact supremum variance is $G_2^2(1) = 8$), and shows for $n = 2, k = 1$ and client gradients $+1, -1 \in \mathcal{B}_2^1(1)$ ($\nabla F = 0$) that $\mathbb{E}\|\overline{\mathbf{g}}_t - \mathbb{E}[\overline{\mathbf{g}}_t]\|_2^2 = 9 > 8 = G_2^2(1)/1$, while matching line 25 ($1 \cdot 1^2 + 8/1 = 9$) with equality.
- **Formalized statement**:
  - `Papers.arxiv_2107_08763.subsampledShuffle_decode_second_moment_le` (`SubsampledGradMoments.lean`): proves $\mathbb{E}\|\overline{\mathbf{g}}_t\|_2^2 \le \max\{d^{1 - 2/p}, 1\} L^2 + \frac{G_p^2(L)}{\gamma n}$ (with $1/p = 0$ at $p = \infty$ via `lpToL2Factor`) for every $\mathcal{R}_p$ satisfying Conditions (i)–(iv) by conditioning on each sampled $k$-subset prior to bounding the mean norm.

---

### 4. Lemma 10 (`lem:E_m-decreasing`, `app_ternary_special_case_DD.tex:14–16`, Appendix B) and $E_0$ Bound (`app_ternary_special_case_DD.tex:32`)

- **Compiled source location (`arXiv:2107.08763v1`)**:
  1. In Appendix B (`app_ternary_special_case_DD.tex:14–16`), Lemma 10 (`lem:E_m-decreasing`) states `eq:E_m-decreasing` with left-hand side
     $$\mathbb{E}_{\mathbf{h} \sim \mathcal{M}_{sh}(\mathcal{D}_{m+1}''^{(k)})}\!\left[\left|\frac{\mathcal{M}_{sh}(\mathcal{D}_{m+1}^{(k)})(\mathbf{h}) - \mathcal{M}_{sh}(\mathcal{D}_{m+1}''^{(k)})(\mathbf{h})}{\mathcal{M}_{sh}(\mathcal{D}_{m+1}''^{(k)})(\mathbf{h})}\right|^\alpha\right] \le \mathbb{E}_{\mathbf{h} \sim \mathcal{M}_{sh}(\mathcal{D}_{m}''^{(k)})}\!\left[\left|\frac{\mathcal{M}_{sh}(\mathcal{D}_{m}^{(k)})(\mathbf{h}) - \mathcal{M}_{sh}(\mathcal{D}_{m}'^{(k)})(\mathbf{h})}{\mathcal{M}_{sh}(\mathcal{D}_{m}''^{(k)})(\mathbf{h})}\right|^\alpha\right].$$
  2. On line 32 of `app_ternary_special_case_DD.tex`, justifying lines 29–30, the text writes *"which together imply that $E_0 = (e^{\epsilon_0} - e^{-\epsilon_0})^\alpha$, where the inequality follows because $\mathcal{R}$ is an $\epsilon_0$-LDP mechanism."*
- **Note**:
  1. In `eq:E_m-decreasing` (line 14), the second term in the left-hand numerator is printed with a double prime $\mathcal{D}_{m+1}''^{(k)}$ instead of a single prime $\mathcal{D}_{m+1}'^{(k)}$ (cf. the definition of $E_m$ on line 8). When $d_k = d'_k \ne d''_k$, the right-hand side vanishes ($\mathcal{D}_m^{(k)} = \mathcal{D}_m'^{(k)}$) while the literally printed left-hand side compares distinct distributions under binary randomized response and is strictly positive.
  2. On line 32, $E_0 \le (e^{\epsilon_0} - e^{-\epsilon_0})^\alpha$ is an upper bound rather than an equality (for instance, when $d_k = d'_k$, $E_0 = 0 < (e^{\epsilon_0} - e^{-\epsilon_0})^\alpha$ for $\epsilon_0 > 0$; also note that for every $\epsilon_0 > 0$ and $\alpha > 0$, $0 < e^{\epsilon_0} - e^{-\epsilon_0} < e^{\epsilon_0}$ and hence $(e^{\epsilon_0} - e^{-\epsilon_0})^\alpha < e^{\epsilon_0 \alpha}$, so line 30 follows directly from line 28 via $E_0 \le (e^{\epsilon_0} - e^{-\epsilon_0})^\alpha$ rather than through the intermediate $e^{\epsilon_0 \alpha}$ expression on line 29).
  *(Minor typographical note in Definition 2, `preliminaries.tex:18`: display `(dp_def)` prints $e^{\epsilon_0}$ in place of $e^\epsilon$ for $(\epsilon, \delta)$-DP; `Defs.lean` formalizes `isCentralDP` with the intended parameter $\epsilon$ via `InformationTheory.IsApproxDP`.)*
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2107_08763.counterexample_lem_Em_decreasing_typo_and_E0_eq` (`Errata.lean`): disproves both the literal inequality `eq:E_m-decreasing` (with $\mathcal{D}''$ in the left-hand numerator) and the literal equality $E_0 = (e^{\epsilon_0} - e^{-\epsilon_0})^\alpha$ on `rr2Kernel 1` ($\epsilon_0 = 1, \alpha = 2$).
- **Amended theorems**:
  - `Papers.arxiv_2107_08763.ternaryChiDiv_special_antitone` (`TernaryConvexity.lean`): proves $E_{m+1} \le E_m$ for all $m \in \mathbb{N}$ and $\alpha \ge 1$ with $\mathcal{D}_{m+1}'^{(k)}$ in the numerator.
  - `Papers.arxiv_2107_08763.ternaryChiDiv_shuffleMech_le` (`SpecialCaseMoment.lean`): proves $E_0 \le (e^{\epsilon_0} - e^{-\epsilon_0})^\alpha$ directly for every $\epsilon_0$-LDP kernel and derives Theorem 4 (`thm:ternary_DP_shuffle`).

## Source & Attribution

- **Title**: *Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed Learning*
- **Author(s)**: Antonious M. Girgis, Deepesh Data, Suhas Diggavi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2107.08763 (`arXiv:2107.08763v1`); arXiv cs.LG (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All mathematical definitions, intermediate lemmas, propositions, corollaries, and main theorems in `arXiv:2107.08763v1` are formalized inside `namespace Papers.arxiv_2107_08763` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional open-conjecture hypotheses. Only Section 4 (`numerics.tex`, empirical simulation plots) and the overview prose of Section 1 (`introduction.tex`) and Appendix A (`app_preliminaries.tex`) contain no new theorems to formalize. Throughout, the discrete output alphabet $[B]$ of a local randomizer is modeled as a finite alphabet `Fin B` (matching `histogram-set`, Conditions (i)–(iv), Section 6, and Appendix C; the parenthetical $B = \infty$ case noted in `main_results.tex:6` is outside this finite-histogram formalization). In Lemma 1 (`lem:RDP_DP`), the optimal infimum `rdpToDpOptimalEps` is certified bounded below and valid for `0 < δ < 1` (while `isCentralDP_of_isRenyiDP_at` and `cldpSgd_privacy_and_convergence` hold for all `δ > 0`). Several mathematical discrepancies in the compiled `v1` statements and proofs are documented with compiling intended-domain counterexamples and repaired sharp theorems in `## Formalization Notes` and `Papers/arxiv_2107_08763/Errata.lean`.

### Shared Mathematical Carriers

- **Discrete Markov kernels & Differential Privacy**: `ProbabilityTheory.IsProbDist`, `InformationTheory.IsDiscreteMarkovKernel`, `InformationTheory.IsPureDP`, `InformationTheory.IsApproxDP`, `InformationTheory.AdjacentDatasets`, and `InformationTheory.bernoulliRandomizedResponse`.
- **Rényi Divergence & Binomial/Multinomial Concentration**: `InformationTheory.hellingerIntegral`, `InformationTheory.renyiDiv`, `TauCeti.Probability.multinomialWeightReal`, `Bin(n, p)`, and `ProbabilityTheory.binomial_real_lt_one_sub_mul_le_exp`.
- **Normed $\ell_p$ Geometry & Convex Optimization**: `WithLp p (Fin d → ℝ)`, `EuclideanSpace ℝ (Fin d)`, `Optimization.metricProj`, `Optimization.hilbertSubdiff`, `Optimization.subdiffOn`, and `TauCeti.realPerspective`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2107.08763v1`) | Key Source Results | Lean Module | Primary Declarations (`Papers.arxiv_2107_08763`) |
|:--- |:--- |:--- |:--- |
| §2 (`preliminaries.tex`) | Definitions 1–4 (`defn:LDPdef`, `defn:central-DP`, `defn:RDP`, `defn:TDP`), ERM (`eq:problem-formulation`), Algorithm 1 (`algo:optimization-algo`) | `Defs.lean` | `isLocalDP`, `isCentralDP`, `isRenyiDP`, `MutuallyAdjacentTriple`, `ternaryChiDiv`, `isTernaryChiDP`, `lpBall`, `IsUnbiasedBoundedVarLdp`, `ermObj`, `cldpClip`, `cldpSgdStep`, `perspectiveRpow` |
| §2 (`preliminaries.tex`) | Lemma 1 (`lem:RDP_DP`), adaptive RDP composition | `RdpToDp.lean` | `rdpToDpEps`, `rdpToDpOptimalEps`, `bddBelow_rdpToDpEps_Ioi`, `rdpToDpOptimalEps_le`, `isCentralDP_of_isRenyiDP_at`, `isCentralDP_of_isRenyiDP`, `seqCompMech`, `isRenyiDP_seqCompMech` |
| §3 & §5 (`main_results.tex`, `general_case.tex`) | Histogram simplex (`histogram-set`), shuffle & subsampled shuffle mechanisms (`shuffle-mech`, `general-distribution`) | `ShuffleMech.lean` | `histogramSet`, `msgHistogram`, `prodShuffleDist`, `shuffleMech`, `shuffleMech_const_eq_multinomialWeightReal`, `subsampledShuffleMech` |
| §5 & App. C (`general_case.tex`, `app_sampling.tex`) | Lemma 2 (`lem:samplig`, subsampling without replacement via ternary $\|\chi\|^\alpha$-DP) | `SamplingReduction.lean` | `subsampled_rdp_of_isTernaryChiDP` |
| §6 & App. B (`ternary_DP_shuffle.tex`, `app_ternary_special_case_DD.tex`) | Theorem 5 (`thm:reduce_special_case`), Lemmas 3, 4, 5, 10 (`lemm:convextiy_ternary_div`, `lem:convex-combinations`, `lem:cvx_tdp`, `lem:E_m-decreasing`) | `TernaryConvexity.lean` | `ternaryChiDiv_convex`, `prodShuffleDist_subset_mixture`, `ternaryChiDiv_erase_le`, `ternaryChiDiv_shuffleMech_le_binomial`, `ternaryChiDiv_special_antitone` |
| §5, §6 & App. B (`general_case.tex`, `ternary_DP_shuffle.tex`, `app_ternary_special_case_DD.tex`) | Theorem 4 (`thm:ternary_DP_shuffle`), Theorem 6 (`thm:ternary_special_case`), Lemma 6 (`lemm:traingle_inequality`), Corollary 1 (`cor:triange_inequality`), Lemma 7 (`lemm:T_same_Bound`) | `SpecialCaseMoment.lean` | `abs_add_rpow_le`, `ternaryChiDiv_le_sum_pearsons`, `pearsonVajda_same_le`, `ternaryChiDiv_same_le`, `kBar`, `shuffleTernaryBound`, `isTernaryChiDP_shuffleMech` |
| §3 & §7 (`main_results.tex`, `general_case.tex`, `app_lower_bound.tex`) | Theorem 1 (`thm:general_case`, RDP upper bound), Theorem 2 (`thm:lower_bound`, RDP lower bound & `eq:compute_ratio_lb`) | `UpperLowerBounds.lean` | `generalUpsilon`, `generalUpperBound`, `isRenyiDP_subsampledShuffleMech`, `rr2Kernel`, `generalLowerBound`, `lowerBoundMu1_ratio_sub_one`, `exists_subsampledShuffleMech_rdp_ge` |
| §8 (`app_optimization_performance.tex`) | Dual-norm subgradient bound, unbiasedness, Lemma 8 (`lem:2nd-moment-bound`) | `SubsampledGradMoments.lean` | `lpToL2Factor`, `norm_euclidean_sq_le_withLp_sq`, `norm_withLp_le_of_mem_hilbertSubdiff_dualLipschitz`, `cldpClip_eq_self_of_norm_le`, `subsampledShuffle_decode_unbiased`, `subsampledShuffle_decode_second_moment_le` |
| §3 & §8 (`main_results.tex`, `app_optimization_performance.tex`) | Lemma 9 (`lem:convergence_sgd`, $T$-step Shamir–Zhang last-iterate projected SGD), Theorem 3 (`thm:main-opt-result`), transcript-expectation bridge | `CldpSgd.lean` | `sgdTraj`, `sgdExpect`, `stochastic_proj_subgrad_last_iterate_le`, `iteratedSubsampledShuffleMech`, `isRenyiDP_iteratedSubsampledShuffleMech`, `sgdPathProb_eq_iteratedSubsampledShuffleMech`, `sgdExpect_eq_sum_iteratedSubsampledShuffleMech`, `cldpSgdOptimalEps`, `cldpSgd_privacy_and_convergence` |
| Non-vacuity & Formalization notes | Intended-domain 2D CLDP-SGD witness & counterexamples (`## Formalization Notes`) | `Errata.lean` | `threePointLdpKernel`, `twoDimThreePointKernel`, `isUnbiasedBoundedVarLdp_twoDimThreePoint`, `exists_cldpSgd_intended_domain_nonvacuous`, `not_bddBelow_rdpToDpEps_of_one_le_delta`, `counterexample_thm_lower_bound_universal`, `counterexample_app_lower_bound_swapped_mixture`, `counterexample_lemma8_hardcoded_bound`, `counterexample_lemma8_step_b_variance`, `counterexample_lem_Em_decreasing_typo_and_E0_eq` |
