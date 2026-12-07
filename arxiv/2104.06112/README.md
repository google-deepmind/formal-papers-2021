# Bahadur Efficiency of the MLE and One-Step Estimator for Quasi-Arithmetic Means of the Cauchy Distribution

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of all theorems, propositions, lemmas, and corollaries of Yuichi Akaoka, Kazuki Okamura, and Yoshiki Otobe, *Bahadur efficiency of the maximum likelihood estimator and one-step estimator for quasi-arithmetic means of the Cauchy distribution* (`arXiv:2104.06112v2`).

## Formalization Notes

The notes below record statement and proof discrepancies identified while formalizing Yuichi Akaoka, Kazuki Okamura, and Yoshiki Otobe, *Bahadur efficiency of the maximum likelihood estimator and one-step estimator for quasi-arithmetic means of the Cauchy distribution*, *Annals of the Institute of Statistical Mathematics* **74** (2022), 895–923 (`arXiv:2104.06112v2`, compiled source `2-LDP-GM-revision.tex`). For each item below, the formalization supplies a compiling counterexample on genuine objects satisfying the source's standing assumptions together with the amended statement proved under standard Lean axioms.

### 1. Theorem 2.2 rate-function integrand typo (`Sec. 2`, line 173)

- **Compiled source (`2-LDP-GM-revision.tex`, lines 171–174)**: The display for the rate function $I(z)$ writes
  $$I(z) = \sup_{\lambda_1, \lambda_2 \in \mathbb{R}} \Bigl( \lambda_1 \mathrm{Re}(f(z)) + \lambda_2 \mathrm{Im}(f(z)) - \log E\bigl[\exp\bigl(\lambda_1 \mathrm{Re}(f(z)) + \lambda_2 \mathrm{Im}(f(z))\bigr)\bigr] \Bigr),$$
  evaluating $f$ at the deterministic point $z$ inside the expectation instead of the random observation $X_1$.
- **Counterexample (`Papers/arxiv_2104_06112/QuasiArithmeticErrata.lean`)**: Defining `printedQuasiArithRateLiteral θ f z` verbatim with $f(z)$ inside $E[\exp(\cdot)]$, `printedQuasiArithRateLiteral_eq_zero` proves `printedQuasiArithRateLiteral θ f z = 0` for all $z \in \mathbb{H}$, and `not_hasLDP_printedQuasiArithRateLiteral_cayleyGen` (with concrete i.i.d. witness `not_hasLDP_printedQuasiArithRateLiteral_infinitePi`) refutes the stated large deviation principle for `cayleyGen β` ($\beta \in \mathbb{H}$).
- **Amended formalization**: `quasiArithRate` (`QuasiArithmeticLDP.lean`) evaluates $\lambda_1 \mathrm{Re}(f(X_1)) + \lambda_2 \mathrm{Im}(f(X_1))$ inside the expectation, matching the proof by the contraction principle.

### 2. Theorem 2.2 compactness failure on open $\mathbb{H}$ for boundary generators (`Sec. 2`, line 175)

- **Compiled source (`2-LDP-GM-revision.tex`, lines 120, 140, 144–146, 170–175)**: Section 1.1 explicitly allows boundary singularities $\alpha \in \mathbb{R}$ ($\mathrm{Im}(\alpha) = 0$) and highlights $f(x) = \log(x + \alpha)$ for $\alpha \in \overline{\mathbb{H}}$, while Theorem 2.2 states that $Y_n = f^{-1}(\frac{1}{n} \sum_{j=1}^n f(X_j))$ satisfies a good-rate-function LDP on the open upper half-plane $\mathbb{H}$. When $\alpha = 0$ ($f =$ `uhpLog`), $Y_n$ is real-valued with positive probability whenever all samples are positive (or all negative), and the sublevel sets of the rate function in $\mathbb{H}$ are non-compact near $\mathbb{R} \setminus \{0\}$.
- **Counterexamples (`Papers/arxiv_2104_06112/QuasiArithmeticErrata.lean`)**: For $f =$ `uhpLog` and $\theta = i$:
  - `prob_quasiArithEstimator_uhpLog_im_eq_zero_ge` proves $P(\mathrm{Im}(Y_{n+1}) = 0) \ge 2^{-(n+1)} > 0$ for every $n \in \mathbb{N}$.
  - `not_isGoodRateFunction_quasiArithRate_uhpLog` proves `¬ IsGoodRateFunction (quasiArithRate i uhpLog)` on $\mathbb{H}$ by exhibiting a sequence inside `{z : ℍ | quasiArithRate i uhpLog z ≤ Real.log 4}` converging in $\mathbb{C}$ to $1 \in \mathbb{R} \setminus \mathbb{H}$.
- **Amended formalization**: `hasLDP_quasiArithEstimator_uhp` (`QuasiArithmeticLDP.lean`) assumes an inline boundary-divergence hypothesis `hbdd` on $\mathbb{H}$ (discharged unconditionally for interior generators `cayleyGen β`, `shiftedInvGen γ`, and `shiftedLogGen γ` with $\gamma \in \mathbb{H}$), while `hasLDP_quasiArithEstimator_shiftedLogGen_slit` (`QuasiArithmeticErrata.lean`) proves the unconditional good-rate-function LDP for `shiftedLogGen γ` ($\gamma \in \mathbb{R}$) on the punctured closed upper half-plane `closedUHPSlit (-γ)`.

### 3. Cauchy score first-component sign flip (`Sec. 4`, line 338)

- **Compiled source (`2-LDP-GM-revision.tex`, line 338)**: Writing the Cauchy score $\Psi(x; \theta)$ in terms of $h(x, \theta) = (x - \theta) / (x - \overline{\theta})$, the intermediate display prints
  $$\Psi(x; \theta) = \frac{1}{\mathrm{Im}(\theta)} \begin{pmatrix} \mathrm{Im}(h(x, \theta)) \\ \mathrm{Re}(h(x, \theta)) \end{pmatrix}.$$
  Because $\partial_\mu \log p(x; (\mu, \sigma)) = \frac{2(x - \mu)}{(x - \mu)^2 + \sigma^2}$ whereas $\mathrm{Im}((x - \theta)^2) = -2(x - \mu)\sigma$, the first component carries an opposite sign; the true vector is $\frac{1}{\mathrm{Im}(\theta)} (-\mathrm{Im}(h(x, \theta)), \mathrm{Re}(h(x, \theta)))^\top$ (note that the final display Eq. (4.2) on line 341 has the correct sign).
- **Counterexample (`Papers/arxiv_2104_06112/BahadurSlope.lean`)**: `cauchyScore_ne_printedCauchyScoreFormula` shows `cauchyScore 1 UpperHalfPlane.I ≠ printedCauchyScoreFormula 1 UpperHalfPlane.I` (first component `1` versus `-1`).
- **Amended formalization**: `cauchyScore_eq` and `oneStepFrom_eq_fisherScoring` (`BahadurSlope.lean`).

### 4. Missing matrix inversion in Eq. (4.3) (`Sec. 4`, line 354)

- **Compiled source (`2-LDP-GM-revision.tex`, line 354)**: Following $I_n(\mu, \sigma) = \frac{n}{2\sigma^2} I_2$, Eq. (4.3) displays
  $$\sqrt{n}(Z_n - \theta) \Rightarrow N\Bigl(0, \frac{1}{2\sigma^2} I_2\Bigr),$$
  printing the Fisher information matrix $(2\sigma^2)^{-1} I_2$ instead of its inverse $2\sigma^2 I_2$ (contrast Eq. (4.4) and Theorem 4.2, which correctly have $4\sigma^2 = \mathrm{tr}(2\sigma^2 I_2)$).
- **Counterexample (`Papers/arxiv_2104_06112/OneStepCLT.lean`)**: `multivariateGaussian_invFisher_ne_printedFisher` distinguishes the two Gaussian measures at $\theta = i$ ($\sigma = 1$), where coordinate variance equals $2$ rather than $1/2$.
- **Amended formalization**: `tendstoInDistribution_oneStepEstimator` and `tendsto_oneStepEstimator_multivariateGaussian` (`OneStepCLT.lean`) establish convergence in distribution to `multivariateGaussian 0 ((2 * θ.im ^ 2) • 1)`.

### 5. Section 6.1 Orlicz space `λ = 0` degeneracy and Lemma 6.3 closed-set `liminf` typo (`Sec. 6.1`, lines 587, 603)

- **Compiled source (`2-LDP-GM-revision.tex`, lines 587, 603)**: Line 587 defines $\mathcal{L} = \{ f : \mathbb{R} \to \mathbb{R} \mid \exists \lambda < +\infty \text{ s.t. } E[\exp(\lambda |f(X_1)|)] < +\infty \}$. Allowing $\lambda = 0$ puts every measurable function into $\mathcal{L}$, collapsing its dual functional $J(l)$ to $+\infty$ everywhere. Line 603 prints $\liminf_{n \to \infty}$ instead of $\limsup_{n \to \infty}$ in the closed-set LDP upper bound of Lemma 6.3.
- **Counterexample (`Papers/arxiv_2104_06112/EmpiricalProcess.lean`)**: `literalDualRateJ_eq_top` proves `literalDualRateJ θ l = ⊤` for every $\theta \in \mathbb{H}$ and every linear functional `l : Module.Dual ℝ (literalExpSpace θ)` on the unguarded space `literalExpSpace θ`.
- **Amended formalization (`EmpiricalProcess.lean`)**: `expIntegrableSubspace` requires `0 < λ`, and `hasLDP_cayleyReEmpiricalProcess` / `hasLDP_cayleyImEmpiricalProcess` prove the full `limsup` closed-set LDP upper bound (with `liminf` corollaries `liminf_cayleyReEmpiricalProcess_isClosed_le` and `liminf_cayleyImEmpiricalProcess_isClosed_le`).

### 6. Second-moment divergence of the unclamped circular one-step estimator (`Sec. 5`, lines 432, 451–453)

- **Compiled source (`2-LDP-GM-revision.tex`, lines 432, 451–453)**: Line 432 sets $W_n = \phi_\alpha(Z_n)$ directly, without clamping $Z_n$ back into $\overline{\mathbb{H}}$, and Theorem 5.3 asserts $\lim_{n \to \infty} n E[|W_n - w|^2] = (1 - |w|^2)^2$ and $\limsup_{n \to \infty} n \mathrm{Var}(W_n) \le (1 - |w|^2)^2$. In finite samples of even size $2m$ ($m \ge 1$), $Z_{2m}$ can enter the lower half-plane and cross the simple pole $\overline{\alpha}$ of $\phi_\alpha$ transversely on a codimension-2 submanifold inside the support of $(P_w^{\mathrm{cc}})^{\otimes 2m}$, causing $E[|W_{2m}|^2] = +\infty$.
- **Counterexample (`Papers/arxiv_2104_06112/CircularCauchyPole.lean`)**: For `poleChartParam` ($\alpha = \frac{4}{5} i$), the admissible Cayley generator `stdCayleyGen` (`isQuasiArithmeticGenerator_stdCayleyGen`, `hasExpMoment_stdCayleyGen`), circular parameter $w = 0$, and any $m \ge 1$:
  - `lintegral_norm_sq_circularOneStepEstimator_eq_top` proves $\int |W_{2m} - 0|^2 \, dP = \infty$ in `ℝ≥0∞`.
  - `not_memLp_two_circularOneStepEstimator` proves `¬ MemLp (circularOneStepEstimator ...) 2 P`.
- **Amended formalization**: `clampedCircularOneStep` (`Ŵ_n = φ_α(clamp_ℍ̄(Z_n))`, `Defs.lean`) maps into the closed unit disc (`norm_clampedCircularOneStep_le_one`, `CircularCauchy.lean`) and satisfies Theorem 5.3 (`var_efficiency_clampedCircularOneStep` and its benchmark specializations in `CircularCauchyVariance.lean`). Theorem 5.2 holds for both raw `circularOneStepEstimator` (`W_n`) and clamped `clampedCircularOneStep` (`Ŵ_n`) (`CircularCauchyBahadur.lean`).

### 7. Circular Bahadur slope domain quantifier and radius sign (`Sec. 5`, line 448; `Sec. 6.4`, line 909)

- **Compiled source (`2-LDP-GM-revision.tex`, lines 448, 909)**: Line 448 writes $\widetilde{b}(\epsilon, w) := \inf\{K(P_w^{\mathrm{cc}} \mid P_{w'}^{\mathrm{cc}}) : |w - w'| > \epsilon\}$ without explicitly specifying $w' \in \mathbb{D}$. Line 909 writes
  $$\widetilde{b}(\epsilon, w) = \log\left(1 + \frac{\epsilon^2}{(1 - |w|^2)(1 - (|w| + \epsilon)^2)}\right),$$
  putting $|w| + \epsilon$ in place of $|w| - \epsilon$ (the KL divergence on $\{w' \in \mathbb{D} : |w - w'| > \epsilon\}$ is minimized along the inward radial direction toward the origin, where $1 - |w'|^2$ is maximized).
- **Counterexample (`Papers/arxiv_2104_06112/CircularCauchyKL.lean`)**: `circularBahadurSlope_lt_printedFormula` proves that for every $w \in \mathbb{D} \setminus \{0\}$ and $\epsilon \in (0, 1 - |w|)$, the exact slope `circularBahadurSlope ε w` is strictly less than the expression using $1 - (|w| + \epsilon)^2$.
- **Amended formalization**: `circularBahadurSlope` (`Defs.lean`), `circularBahadurSlope_eq` (`CircularCauchyKL.lean`), and `tendsto_circularBahadurSlopeReal_div_sq` (`CircularCauchyKL.lean`).

### 8. Möbius derivative bounds and mean-value neighborhood in Section 6.4 (`Sec. 6.4`, lines 918–920, 932–934, 937, 942, 951)

- **Compiled source (`2-LDP-GM-revision.tex`, lines 918–920, 932–934, 937, 942, 951)**:
  - Lines 932–934 state $\sup_{z \in \mathbb{H}} |\phi_\alpha'(z)| \le 2\mathrm{Im}(\alpha)$ and $\sup_{z \in \mathbb{H}} |\phi_\alpha''(z)| \le 4\mathrm{Im}(\alpha)$ (putting $\mathrm{Im}(\alpha)$ in the numerator instead of the denominator: on $\overline{\mathbb{H}}$ the sharp uniform bounds are $2 / \mathrm{Im}(\alpha)$ and $4 / \mathrm{Im}(\alpha)^2$), and lines 937, 942, and 951 repeat the $4\mathrm{Im}(\alpha)$ factor unsquared in the $L^2$ truncation bound.
  - Line 918 bounds $P(|W_n - w| > \epsilon) \le P(|Z_n - \theta| > \epsilon')$ using $\epsilon' = \epsilon / \sup_{|z-\theta| \le \epsilon} |\phi_\alpha'(z)|$ with the supremum taken over $\{z : |z - \theta| \le \epsilon\}$ rather than $\{z \in \overline{\mathbb{H}} : |z - \theta| \le \epsilon'\}$ (when $|\phi_\alpha'(\theta)| < 1$, $\epsilon' > \epsilon$).
- **Counterexamples (`Papers/arxiv_2104_06112/CircularCauchy.lean`)**: At $\alpha = \frac{1}{2} i \in \mathbb{H}$ and $z = \frac{1}{4} i \in \mathbb{H}$:
  - `norm_deriv_mobiusToDisc_gt_two_mul_im_example` proves $\|\phi_\alpha'(z)\| = 16/9 > 1 = 2\mathrm{Im}(\alpha)$.
  - `norm_deriv2_mobiusToDisc_gt_four_mul_im_example` proves $\|\phi_\alpha''(z)\| = 128/27 > 2 = 4\mathrm{Im}(\alpha)$.
- **Amended formalization**: `norm_deriv_mobiusToDisc_le` ($\le 2/\mathrm{Im}(\alpha)$ on $\overline{\mathbb{H}}$) and `norm_mobiusToDisc_sub_deriv_mul_le` (remainder constant $4/|\theta - \overline{\alpha}| + 2/|\theta - \overline{\alpha}|^2$) in `CircularCauchyKL.lean`, `norm_clampedCircularOneStep_sub_deriv_mul_le_of_le` and `eventually_circular_bahadur_ratio_lt` (with quadratic threshold $r(\epsilon) = \epsilon / (|\phi_\alpha'(\theta)| + (K / |\phi_\alpha'(\theta)|)\epsilon)$) in `CircularCauchy.lean`, and `tendsto_mul_mse_clampedCircularOneStep_linearization` (`CircularCauchyVariance.lean`).

## Source & Attribution

- **Title**: *Bahadur efficiency of the maximum likelihood estimator and one-step estimator for quasi-arithmetic means of the Cauchy distribution*
- **Author(s)**: Yuichi Akaoka, Kazuki Okamura, Yoshiki Otobe
- **Copyright**: Copyright © 2021 Yuichi Akaoka, Kazuki Okamura, Yoshiki Otobe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.06112 (`arXiv:2104.06112`, version `arXiv:2104.06112v2`); DOI: https://doi.org/10.1007/s10463-021-00818-y; *Annals of the Institute of Statistical Mathematics* **74** (2022), 895–923
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source Coverage & Formalization Notes

- **Compiled source coverage (`arXiv:2104.06112v2`)**: Formalizes every mathematical definition, construction, equation, lemma, proposition, and theorem in Sections 1–6 (`2-LDP-GM-revision.tex`, lines 105–960) and the equivariance / standardization identities in Appendix A (lines 1191–1205) across all 23 modules in `Papers.arxiv_2104_06112`, with zero `sorry`s. Eight statement discrepancies discovered in `arXiv:2104.06112v2` are amended in the main theorems and equipped with compiling counterexamples in `## Formalization Notes`.
- **Theorem 2.2 domain and rate integrand**: The repaired rate function integrates `f(X₁)` inside the expectation (`QuasiArithmeticLDP.lean`). On the open upper half-plane `ℍ`, the good-rate-function LDP holds under the inline boundary-divergence hypothesis `hbdd` (discharged unconditionally for interior generators `cayleyGen β`, `shiftedInvGen γ`, and `shiftedLogGen γ` with `γ ∈ ℍ`); for boundary logarithmic generators `shiftedLogGen γ` (`γ ∈ ℝ`), the full good-rate-function LDP is proved on the punctured closed upper half-plane `closedUHPSlit (-γ)` (`QuasiArithmeticErrata.lean`), matching the explicit counterexample for `uhpLog` on `ℍ`.
- **Theorem 5.3 UHP clamping**: Because the unclamped circular one-step estimator `W_n = φ_α(Z_n)` (`circularOneStepEstimator`) fails to have finite second moment for even sample sizes `2m` (`CircularCauchyPole.lean`), Theorem 5.3 is formalized for the closed-upper-half-plane clamped estimator `Ŵ_n = φ_α(clamp_ℍ̄(Z_n))` (`clampedCircularOneStep` in `CircularCauchyVariance.lean`). Theorem 5.2 is proved for both `W_n` and `Ŵ_n` (`CircularCauchyBahadur.lean`).
- **Appendix A simulation tables & open remarks**: The four Monte Carlo numerical tables in Appendix A (lines 962–1189, `10⁶` simulated runs in R) and the paper's explicit open remarks/conjectures (lines 182–184 on general inaccuracy rates, line 281 on `K(P_γ | P_θ) = I_θ(γ)`—where `I_θ(γ) ≤ K(P_γ | P_θ)` and strictness off `γ = θ` are proved in `CauchyKL.lean`—and line 1203 on consistency of median-adjusted `Ỹ_n`) are empirical computations or unproved remarks rather than theorems. Positive affine equivariance and standardization of `Z̃_n` for `uhpLog` are proved for even sample sizes `2 * (m + 1)` (`MedianAdjusted.lean`), matching lines 1203–1204.

## Module Map

All declarations live strictly inside `namespace Papers.arxiv_2104_06112` and are re-exported by [`Papers/arxiv_2104_06112.lean`](Papers/arxiv_2104_06112/).

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2104_06112/Defs.lean) | Core definitions: `cauchyUHP`, `cayleyKernel`, `bahadurSlope`, `arconesRate`, `cauchyScore`, `cauchyFisherMatrix`, `IsQuasiArithmeticGenerator`, `HasExpMoment`, `uhpLog`, `quasiArithEstimator`, `oneStepEstimator`, `cauchyMLE`, `medianAdjustedOneStep`, `circularCauchyMeasure`, `mobiusToDisc`, `circularOneStepEstimator`, `clampedCircularOneStep`, `circularBahadurSlope`. |
| [`Generators.lean`](Papers/arxiv_2104_06112/Generators.lean) | Conformal/domain API on `closedUHPSlit`, M-estimator zero-sum equivalence (lines 186–189), residue expectation identity Eq. (1.1) (`integral_generator_cauchyUHP`), and Eq. (1.2) moment integrability (`HasExpMoment.integral_eq`). |
| [`BenchmarkGenerators.lean`](Papers/arxiv_2104_06112/BenchmarkGenerators.lean) | Verification of generator axioms, `HasExpMoment`, and mean/inverse relations for `shiftedLogGen γ` (`γ ∈ closedUHP`), `cayleyGen β` (`β : ℍ`), and `shiftedInvGen γ` (`γ : ℍ`) (Section 1.1, lines 139–149). |
| [`QuasiArithmeticLDP.lean`](Papers/arxiv_2104_06112/QuasiArithmeticLDP.lean) | Theorem 2.1 sub-Gaussian tail bound (`quasiArithEstimator_subgaussian_tail`) and amended Theorem 2.2 LDP on `ℍ` (`hasLDP_quasiArithEstimator_uhp`). |
| [`QuasiArithmeticErrata.lean`](Papers/arxiv_2104_06112/QuasiArithmeticErrata.lean) | Benchmark LDPs on `ℍ` (`cayleyGen`, `shiftedInvGen`, interior `shiftedLogGen`) and on `closedUHPSlit (-γ)` (`shiftedLogGen`, `γ ∈ ℝ`), plus Theorem 2.2 counterexamples (`printedQuasiArithRateLiteral_eq_zero`, `not_hasLDP_printedQuasiArithRateLiteral_cayleyGen`, `prob_quasiArithEstimator_uhpLog_im_eq_zero_ge`, `not_isGoodRateFunction_quasiArithRate_uhpLog`). |
| [`CauchyKL.lean`](Papers/arxiv_2104_06112/CauchyKL.lean) | Cauchy residue expectations for powers of `cayleyKernel`, sub-Gaussian MGF bounds Eqs. (6.7)–(6.8), Proposition 3.1 Chyzak–Nielsen KL formula (`klDiv_cauchyUHP`), `SL(2, ℝ)` invariance (`klDiv_cauchyUHP_smul`, `arconesRate_smul`), and `arconesRate_le_klDiv` / `arconesRate_lt_klDiv_of_ne`. |
| [`BahadurSlope.lean`](Papers/arxiv_2104_06112/BahadurSlope.lean) | Exact Bahadur slope Eq. (3.2) (`bahadurSlope_eq`), small-radius asymptotics Eq. (3.3) (`tendsto_bahadurSlopeReal_div_sq`), Bahadur–Gupta–Zabell lower bound (`bahadur_gupta_zabell_lower_bound`), Cauchy score `cauchyScore_eq`, line 338 counterexample (`cauchyScore_ne_printedCauchyScoreFormula`), Fisher-scoring form `oneStepFrom_eq_fisherScoring`, and complex Cramér–Rao bound Eq. (4.4) (`complex_cramer_rao_cauchyUHP`). |
| [`EmpiricalProcess.lean`](Papers/arxiv_2104_06112/EmpiricalProcess.lean) | Repaired `0 < λ` Orlicz space (`expIntegrableSubspace`) and `dualRateJ`, line 587 counterexample (`literalDualRateJ_eq_top`), Lemma 6.3 (`hasLDP_cayleyReEmpiricalProcess`, `hasLDP_cayleyImEmpiricalProcess`), and zero-set rate identities Eqs. (6.3)–(6.4). |
| [`Likelihood.lean`](Papers/arxiv_2104_06112/Likelihood.lean) | Coercivity of the likelihood score, existence/uniqueness under `HasSubhalfMultiplicity` (`existsUnique_sum_cayleyKernel_eq_zero`), Borel measurability `measurable_cauchyMLE`, positive affine equivariance, and `cauchyUHP I` standardization (`identDistrib_cauchyMLE_standardized`). |
| [`MLEConsistency.lean`](Papers/arxiv_2104_06112/MLEConsistency.lean) | Exponential tightness `exists_compact_cauchyMLE_compl_isBigO` (Lemma 6.1) and LD-consistency `cauchyMLE_dist_ge_isBigO` (Proposition 6.4). |
| [`BahadurMLE.lean`](Papers/arxiv_2104_06112/BahadurMLE.lean) | Positive finite-sample tail probabilities `cauchyMLE_tail_prob_pos` and exact Bahadur efficiency of the Cauchy MLE (`bahadur_efficiency_cauchyMLE`, `limsup_limsup_cauchyMLE_bahadur_ereal`, Theorem 3.2). |
| [`ShiftedLogVariance.lean`](Papers/arxiv_2104_06112/ShiftedLogVariance.lean) | Integral contour evaluations and asymptotic variance Eq. (4.5) for `shiftedLogGen γ` (`γ ∈ closedUHP`). |
| [`BenchmarkVariance.lean`](Papers/arxiv_2104_06112/BenchmarkVariance.lean) | Delta-method asymptotic variance Eq. (4.5) and `L²`-boundedness for `shiftedLogGen γ` (`γ ∈ closedUHP`), `cayleyGen β` (`β : ℍ`), and `shiftedInvGen γ` (`γ : ℍ`). |
| [`MedianAdjusted.lean`](Papers/arxiv_2104_06112/MedianAdjusted.lean) | Complex-Euclidean covariance API, Borel measurability of `oneStepEstimator`, positive affine equivariance and standardization of `medianAdjustedOneStep` for `uhpLog` on even samples `2 * (m + 1)` via `centralSampleMedian` (Appendix A), CLT for `quasiArithEstimator`, and local/global `oneStepFrom` bounds. |
| [`OneStepCLT.lean`](Papers/arxiv_2104_06112/OneStepCLT.lean) | Fisher-step covariance, repaired inverse-Fisher bivariate Gaussian CLT Eq. (4.3) (`tendstoInDistribution_oneStepEstimator`), `√n`-consistency in probability, and line 354 counterexample (`multivariateGaussian_invFisher_ne_printedFisher`). |
| [`OneStepTail.lean`](Papers/arxiv_2104_06112/OneStepTail.lean) | Strict tail positivity `oneStepEstimator_tail_prob_pos` and exponential proximity `oneStepEstimator_sub_cauchyMLE_isBigO` (Eq. (6.6)). |
| [`OneStepBahadur.lean`](Papers/arxiv_2104_06112/OneStepBahadur.lean) | Exact Bahadur efficiency of `oneStepEstimator` (`bahadur_upper_bound_oneStepEstimator`, `bahadur_efficiency_oneStepEstimator`, Theorem 4.1) and specializations to `shiftedLogGen`, `cayleyGen`, and `shiftedInvGen`. |
| [`OneStepVariance.lean`](Papers/arxiv_2104_06112/OneStepVariance.lean) | Uniform `L²`-integrability of `√n (Z_n - θ)`, Theorem 4.2 exact MSE and variance efficiency (`tendsto_mul_mse_oneStepEstimator`, `tendsto_mul_complexVariance_oneStepEstimator`), and benchmark corollaries. |
| [`CircularCauchyKL.lean`](Papers/arxiv_2104_06112/CircularCauchyKL.lean) | Möbius bijections `mobiusToDisc`/`mobiusFromDisc`, bridge to `TauCeti.Probability.wrappedCauchyMeasure`, Lemma 5.1 KL identity (`klDiv_circularCauchyMeasure`), exact circular Bahadur slope `circularBahadurSlope_eq`, line 909 counterexample `circularBahadurSlope_lt_printedFormula`, Eq. (6.11), and conformal Fisher identity. |
| [`CircularCauchyPole.lean`](Papers/arxiv_2104_06112/CircularCauchyPole.lean) | Infinite second moment of the unclamped circular estimator `W_{2m}` (`poleChartParam`, `stdCayleyGen`, `lintegral_norm_sq_circularOneStepEstimator_eq_top`, `not_memLp_two_circularOneStepEstimator`). |
| [`CircularCauchy.lean`](Papers/arxiv_2104_06112/CircularCauchy.lean) | UHP clamping contractivity, `‖Ŵ_n‖ ≤ 1`, unconditional `MemLp` (`memLp_clampedCircularOneStep`), Section 6.4 Möbius derivative counterexamples (`norm_deriv_mobiusToDisc_gt_two_mul_im_example`, `norm_deriv2_mobiusToDisc_gt_four_mul_im_example`), circular tail positivity, and Bahadur upper bound. |
| [`CircularCauchyBahadur.lean`](Papers/arxiv_2104_06112/CircularCauchyBahadur.lean) | Circular Bahadur–Gupta–Zabell lower bound, Theorem 5.2 exact Bahadur efficiency (`bahadur_efficiency_circularOneStepEstimator`, `bahadur_efficiency_clampedCircularOneStep`), and benchmark corollaries. |
| [`CircularCauchyVariance.lean`](Papers/arxiv_2104_06112/CircularCauchyVariance.lean) | Linearization MSE vanishing (`tendsto_mul_mse_clampedCircularOneStep_linearization`), Theorem 5.3 exact MSE and variance efficiency for `clampedCircularOneStep` (`var_efficiency_clampedCircularOneStep`), and benchmark corollaries. |

## Verification

On the frozen commit, check the full library via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2104_06112
lake exe axioms --module Papers.arxiv_2104_06112
```
