# Dimorphic Properties of Bernoulli Random Variable (`arXiv:2112.14886v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 (`v4.36.0`) formalization of Taekyun Kim, Dae San Kim, Hyunseok Lee, and
Seong-Ho Park, *Dimorphic properties of Bernoulli random variable* (`arXiv:2112.14886v1`,
`main.tex`).

## Formalization Notes

All formalizable statements in `main.tex` (`arXiv:2112.14886v1`)
are formalized verbatim, except for two statement discrepancies in the compiled preprint source that
are false as printed and are formalized in amended form (with explicit counterexample witnesses on
canonical product probability spaces in [`Errata.lean`](Papers/arxiv_2112_14886/Errata.lean)).

### 1. Section 1, Eq. (6) (TeX label `7` at `main.tex:112`): Finite upper summation bound $n$ instead of $\infty$

- **Source location**: `main.tex:110-113` (`arXiv:2112.14886v1`), compiled as Eq. (6) (note that
  `main.tex` assigns TeX label `7` to Eq. (6) at line 112, TeX label `8` to Eq. (7) at line 116,
  and TeX label `6` to Eq. (8) at line 123).
- **Note**: For a discrete random variable $X$ with probability mass function
  $p(j) = P\{X = j\}$ ($j = 1, 2, \dots$), the printed formula writes
  $$E[X^n] = \sum_{i=1}^{n} i^n p(i), \quad (n \in \mathbb{N}),$$
  truncating the sum at $i = n$ rather than summing over all $i \ge 1$ (and stating "the
  expectation of $X$" in the preceding sentence while displaying the $n$-th moment $E[X^n]$).
- **Counterexample** (`erratum1_eq7_counterexample` in [`Errata.lean`](Papers/arxiv_2112_14886/Errata.lean)): On the
  canonical probability space `canonicalJointMeasure 1 (1 / 2) 2`, the paper's own random variable
  $Y_2 = X_1 + X_2$ satisfies $Y_2 \ge 1$ almost surely (since $P\{X_1 = 1\} = 1$) with total mass
  $\sum_{j=0}^{\infty} P\{Y_2 = j + 1\} = 1$ (specifically $P\{Y_2 = 1\} = 1/2$, $P\{Y_2 = 2\} =
  1/2$, and $P\{Y_2 = k\} = 0$ for $k = 0$ or $k \ge 3$). At exponent $n = 1$,
  $$E[Y_2^1] = \frac{3}{2} \neq \frac{1}{2} = \sum_{i=1}^{1} i^1 P\{Y_2 = i\}.$$
- **Adjusted formulation** (`eq7_repaired_tsum` in [`Errata.lean`](Papers/arxiv_2112_14886/Errata.lean)): For any measurable
  $X : \Omega \to \mathbb{N}$ supported almost surely on $\{1, 2, \dots\}$ with finite $n$-th
  moment (`Integrable (fun ω ↦ (X ω : ℝ) ^ n) P`),
  $$E[X^n] = \sum_{j=0}^{\infty} (j + 1)^n P\{X = j + 1\}.$$

### 2. Section 3, Eq. (28) (`main.tex:274-275`), Theorem 4 (`main.tex:281`), and Section 4 (`main.tex:294`): Omitted expectation operator $E$

- **Source location**: `main.tex:274-275`, `281`, and `294`
  (`arXiv:2112.14886v1`).
- **Note**: Whereas Eq. (27) (`main.tex:267-269`) correctly contains the inner
  expectation $\int_{-\pi}^{\pi} E[e^{i\theta(Z_{n,\lambda}(\alpha) - l)}]\, d\theta$, the
  subsequent lines of Eq. (28), Theorem 4, and the Conclusion omit the expectation symbol `E`
  and print
  $$\frac{1}{2\pi} \int_{-\pi}^{\pi} \bigl[e^{i\theta(Z_{n,\lambda}(\alpha) - l)}\bigr]\, d\theta
  = (-1)^{n - l} \frac{\alpha^{l + 1}}{\lambda^{n + 1}}
  \frac{\Gamma(\alpha / \lambda)}{\Gamma(n + \alpha / \lambda + 1)}
  \sum_{m=l}^{n} S_{2,\lambda}(n+1, m+1)\, S_1(m+1, l+1).$$
  Without the expectation $E$, the left-hand side depends pointwise on the sample point $\omega$
  and evaluates to $\mathbf{1}_{\{Z_{n,\lambda}(\alpha)(\omega) = l\}} \in \{0, 1\}$, whereas the
  right-hand side equals the probability $P\{Z_{n,\lambda}(\alpha) = l\} \in (0, 1)$.
- **Counterexample** (`erratum2_thm4_missing_expectation_counterexample` in
  [`Errata.lean`](Papers/arxiv_2112_14886/Errata.lean)): At $n = 1, l = 1, \alpha = 1, \lambda = 1/2$ (satisfying all
  hypotheses $0 \le l \le n$, $\alpha > 0$, $\lambda \in (0, 1)$) on
  `canonicalJointMeasure 1 (1 / 2) 1`, the right-hand side equals $2/3$ (matching
  $P\{Z_{1, 1/2}(1) = 1\} = 2/3$), whereas for **every** sample point $\omega$, the un-averaged
  contour integral takes value $1$ or $0$ and hence never equals $2/3$.
- **Adjusted formulation** (`stirling_sum_eq_gamma_ratio_mul_fourier_add_one`,
  `stirling_sum_eq_gamma_ratio_mul_fourier`, and
  `theorem4_fourier_integral_eq_gamma_ratio_mul_stirling_sum` in
  [`FourierIdentities.lean`](Papers/arxiv_2112_14886/FourierIdentities.lean), restated in
  `erratum2_eq28_and_thm4_repaired` in [`Errata.lean`](Papers/arxiv_2112_14886/Errata.lean)): Restoring the inner
  expectation $\int_{-\pi}^{\pi} E[e^{i\theta(Z_{n,\lambda}(\alpha) - l)}]\, d\theta$ yields the
  exact identity for all $l \le n$, $\alpha > 0$, and $\lambda > 0$.

### Minor Editorial Notes (Non-Mathematical / Routine Standing Conventions)

- **Equation numbering and notation**: `main.tex` places TeX label `7` (`main.tex:112`, compiled
  as Eq. (6)) and TeX label `8` (`main.tex:116`, compiled as Eq. (7)) before TeX label `6`
  (`main.tex:123`, compiled as Eq. (8)), writes $\sigma_{n,\lambda}^2$ without $(\alpha)$ in the
  prose of Lemma 1 (`main.tex:168`), and uses "identically independent" (`main.tex:79, 118, 142,
  285`) for mutually independent Bernoulli random variables with trial-dependent success
  probabilities.
- **Routine domain conditions**: Eq. (5) converges on $|\lambda t| < 1$, Eqs. (16)–(17) and
  Eqs. (24)–(25) use $\lambda \neq 0$, and Theorem 3 holds in fact for all $\lambda \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Dimorphic properties of Bernoulli random variable*
- **Authors**: Taekyun Kim, Dae San Kim, Hyunseok Lee, and Seong-Ho Park
- **Copyright**: Copyright © 2021 Taekyun Kim, Dae San Kim, Hyunseok Lee, and Seong-Ho Park
  (retained under the source license; no separate copyright line appears in the compiled preprint
  source).
- **Source**: `arXiv:2112.14886v1` (2021-12-29),
  [https://arxiv.org/abs/2112.14886](https://arxiv.org/abs/2112.14886)
- **Source Paper License**: Creative Commons Attribution 4.0 International
  ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: As provided under Section 5 of CC BY 4.0 (see
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)),
  the source paper is offered as-is and without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 formalization files under
  [`Papers/arxiv_2112_14886/`](.) and [`Papers/arxiv_2112_14886.lean`](Papers/arxiv_2112_14886/),
  along with `README.md`, are an AI-generated adapted work translating the
  definitions, equations, lemmas, and theorems of `arXiv:2112.14886v1` into Lean 4, generalizing
  minor unused parameter restrictions and documenting two repaired statement discrepancies (see
  `## Formalization Notes`). No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2112_14886.lean`](Papers/arxiv_2112_14886/)
  (`Papers.arxiv_2112_14886`, all declarations in `namespace Papers.arxiv_2112_14886`).
- Reusable combinatorial and probabilistic infrastructure used directly by this formalization:
  - `PaperLib.Combinatorics.Enumerative.Stirling`,
    `PaperLib.Combinatorics.Enumerative.DegenerateStirling`,
    `PaperLib.Combinatorics.Enumerative.DegenerateBell`, and
    `PaperLib.Combinatorics.Enumerative.DegenerateStirlingSecond`: signed Stirling numbers
    of the first kind $S_1(n, k)$, degenerate falling factorials $(x)_{n,\lambda}$, real
    degenerate exponential $e_\lambda^x(t)$, degenerate Stirling numbers of the second kind
    $S_{2,\lambda}(n, k)$, falling-factorial basis expansions (Eqs. (1)–(4)), Stirling
    orthogonality, and classical limits $\lambda \to 0$.
  - `TauCeti.Probability.Distributions.Bernoulli.Basic` and
    `TauCeti.Probability.Distributions.PoissonBinomial.Moments`: native Bernoulli laws
    `Ber((1 : ℕ), 0, p)` and Poisson-binomial laws, moments, and probability generating functions.

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`BernoulliSums.lean`](Papers/arxiv_2112_14886/BernoulliSums.lean) | Section 1 (Eqs. (8)–(11); Eq. (7) via Mathlib's `variance_eq_sub`) & Section 2 (Eqs. (12)–(22), Lemma 1, Theorem 2) | `harmonicSuccessProb`, `deformedSuccessProb`, `bernoulliPartialSum`, `hasLaw_bernoulliPartialSum`, `hasLaw_harmonicSum`, `hasLaw_deformedSum`, `integral_harmonicSum`, `variance_harmonicSum`, `integral_deformedSum`, `variance_deformedSum`, `lemma1_deformedSum_mean_and_variance`, `theorem2_dimorphic`, `theorem2_dimorphic_complex` |
| [`CanonicalSpace.lean`](Papers/arxiv_2112_14886/CanonicalSpace.lean) | Sections 1–2 canonical product probability space | `canonicalHarmonicMeasure`, `canonicalDeformedMeasure`, `canonicalJointMeasure`, `canonicalHarmonicVar`, `canonicalDeformedVar`, `iIndepFun_canonicalHarmonicVar`, `hasLaw_canonicalHarmonicVar`, `iIndepFun_canonicalDeformedVar`, `hasLaw_canonicalDeformedVar`, `exists_canonical_dimorphic_witness` |
| [`StirlingIdentities.lean`](Papers/arxiv_2112_14886/StirlingIdentities.lean) | Section 1 (Eq. (5)) & Section 3 (Eqs. (23)–(25), Theorem 3) | `hasSum_degenerateStirlingSecond_div_factorial`, `tsum_add_degenerateStirlingSecond_div_factorial`, `sum_Icc_degenerateStirlingSecond_mul_signedStirlingFirst`, `degenerateDescPochhammer_succ_eq_X_mul_sum_stirling`, `degenerateDescFactorial_succ_eq_factorial_mul_integral`, `integral_one_add_pow_bernoulliPartialSum`, `integral_factorial_mul_one_sub_div_pow_harmonicSum`, `stirling_sum_generating_eq_factorial_mul_integral`, `theorem3_stirling_sum_eq_expectation_choose` |
| [`FourierIdentities.lean`](Papers/arxiv_2112_14886/FourierIdentities.lean) | Section 3 (Eqs. (26)–(28), Theorem 4) | `integral_exp_I_mul_int_eq`, `fourier_integral_harmonicSum`, `prod_one_add_div_eq_gamma_div`, `fourier_integral_deformedSum_eq_choose`, `stirling_sum_eq_gamma_ratio_mul_fourier_add_one`, `stirling_sum_eq_gamma_ratio_mul_fourier`, `fourier_integral_eq_prob`, `theorem4_fourier_integral_eq_gamma_ratio_mul_stirling_sum`, `exists_canonical_stirling_fourier_witness` |
| [`Errata.lean`](Papers/arxiv_2112_14886/Errata.lean) | Section 1 (Eq. (6), TeX label `7`), Section 3 (Eq. (28), Theorem 4), & Section 4 (Conclusion) | `erratum1_eq7_counterexample`, `eq7_repaired_tsum`, `erratum2_thm4_missing_expectation_counterexample`, `erratum2_eq28_and_thm4_repaired` |

## Scope Notes

- **Parameter generalizations**: Lemma 1, Theorem 2, and Theorem 4 hold in our formalization for all
  $n \in \mathbb{N}$ and $\lambda > 0$ (generalizing $n \ge 1$ and $\lambda \in (0, 1)$), and
  Theorem 3 holds for every $\lambda \in \mathbb{R}$.
- **Formalization notes**: two statement discrepancies in `arXiv:2112.14886v1` are documented with
  compiling canonical counterexamples and adjusted formulations in `## Formalization Notes` and
  [`Errata.lean`](Papers/arxiv_2112_14886/Errata.lean).
