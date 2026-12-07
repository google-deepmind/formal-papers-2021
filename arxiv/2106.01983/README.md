# The Gamma Function and a Certain Sequence of Differences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **David E. Radford**, *The gamma function and a certain sequence of differences* (`arXiv:2106.01983v1`).

## Source & Attribution

- **Title**: *The gamma function and a certain sequence of differences*
- **Author(s)**: David E. Radford (Department of Mathematics, Statistics and Computer Science, University of Illinois at Chicago)
- **Copyright**: Copyright © 2021 David E. Radford (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2106.01983](https://arxiv.org/abs/2106.01983) (`arXiv:2106.01983v1`, posted 2021-06-03); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2106_01983.lean` and `Papers/arxiv_2106_01983/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from `arXiv:2106.01983v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, corollary, theorem, displayed series/integral estimate, and concluding remark in `arXiv:2106.01983v1` (Sections 0–5) is formalized and proved unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions. All paper-specific declarations are placed in `namespace Papers.arxiv_2106_01983`:

- **Section 0 — Factorial-root intervals and minimal threshold $n_a$ (``)**:
  Strict monotonicity of $\sqrt[n]{n!}$ for $n \ge 1$, existence of $n \ge 1$ with $a^n \le n!$, definition of the minimal integer $n_a$, and characterization of $n_a$ for $a > 1$ as the unique integer $n \ge 2$ satisfying $a \in (\sqrt[n-1]{(n-1)!}, \sqrt[n]{n!}]$, together with the interval-length sequence $\sigma_n = \sqrt[n+1]{(n+1)!} - \sqrt[n]{n!}$.
- **Section 1 — Smooth root-Gamma function $G(x) = \Gamma(x+1)^{1/x}$ and Weierstrass series (``)**:
  Smoothness and positivity of $f(x) = \frac{\ln \Gamma(x+1)}{x}$ and $G(x) = e^{f(x)}$ on $(0, \infty)$; Mean Value Theorem representation $\sigma_n = G(n+1) - G(n) = G'(x)$ for some $x \in (n, n+1)$; Weierstrass series expansions for $\ln \Gamma(x)$, $f(x)$, $(\ln \Gamma)'(x)$, $x f'(x)$, and $x^2 f''(x)$; strict concavity $x^2 f''(x) < 0$, $\lim_{x \to \infty} x^2 f''(x) = -1$, convexity of $-f$ on $(0, \infty)$, and the refined logarithm lower bound $\frac{a}{1+a} < \frac{3a^2 + 2a}{2(1+a)^2} < \ln(1+a)$; integral-test bounds $\frac{x}{x+1} < g(x) < 1 - \frac{1}{(x+1)^2}$, $\lim_{x \to \infty} g(x) = 1$, and Basel tail evaluation $g(m) = m\left(\frac{\pi^2}{6} - \sum_{n=1}^m \frac{1}{n^2}\right)$ for $g(x) = \sum_{n=1}^\infty \frac{x}{(x+n)^2}$.
- **Section 2 — Asymptotics and integer evaluations of $h(x) = x f'(x)$ (``)**:
  Integral-test bounds $1 - \frac{\ln(1+x)}{x} < h(x) < \frac{x}{x+1}$ and resulting bounds and limits for $d(x) = 1 - h(x)$ and $x^2(f''(x) + f'(x)^2)$; summation identities (``, ``) expressing $h(m)$ and $d(m)$ via Euler–Mascheroni approximants $C_n = H_n - \ln n$ and $D_m = H_m - \ln(\sqrt[m]{m!})$ (``); strict monotonicity and limit $C + 1$ of $(D_m)_{m \ge 1}$; limits $\lim_{x \to \infty} G'(x) = \lim_{x \to \infty} \frac{G(x)}{x} = \frac{1}{e}$ and $\lim_{x \to \infty} x G''(x) = 0$; and two-sided derivative bounds $\frac{G(x)}{x+1} R(x) \le G'(x) \le \frac{G(x)}{x+1}$ with strict monotonicity of $R(x)$ and $\frac{G(x)}{(x+1)(1+x)^{1/x}}$.
- **Section 3 — Rescaled derivative $A(x) = e G'(x)$, Gordon's trigamma bounds, and $a(x) = (A(x) - 1)x$ (``)**:
  Complete proof of Gordon's two-sided trigamma inequalities $\frac{1}{x} + \frac{1}{2x^2} + \frac{1}{6(x + 1/14)^3} < \psi'(x) < \frac{1}{x} + \frac{1}{2x^2} + \frac{1}{6x^3}$ on $(0, \infty)$, yielding `` and ``; second-derivative limit $\lim_{x \to \infty} x^2 G''(x) = -\frac{1}{2e}$; and L'Hôpital limit $\lim_{x \to \infty} a(x) = \frac{1}{2}$.
- **Section 4 — Concavity threshold of $G(x)$ and Euler–Mascheroni / trigamma inequalities (``)**:
  Analysis of $D(x) = \frac{3x - 1}{6} - (\ln(1+x))^2$, its unique turning point $a \in (7.61316, 7.61317)$, and its unique root $c \in (17.11650, 17.11651)$, establishing Proposition 1 (``); analytical proof of $G''(x) < 0$ across $[1, \infty)$; and Corollaries 3 and 4 (``, ``) for all integers $m \ge 1$.
- **Section 5 — Monotonicity, bounds, and asymptotics for $\sigma_n$ and $S_n = e \sigma_n$ (``)**:
  Theorem 1 (``): $\lim_{n \to \infty} \sigma_n = \frac{1}{e}$ and $0.42 > \sigma_1 > \sigma_2 > \sigma_3 > \cdots > \frac{1}{e}$; Theorem 2 (``): $\lim_{n \to \infty} S_n = 1$, $1.15 > S_1 > S_2 > S_3 > \cdots > 1$, $1 + \frac{a(n+1)}{n+1} < S_n < 1 + \frac{a(n)}{n}$ for $n \ge 18$ (and all $n \ge 1$), and $\lim_{n \to \infty} a(n) = \frac{1}{2}$; and the concluding remarks on $\lim_{n \to \infty} (S_n - 1)n = \frac{1}{2}$ and sequences $(a_n)_{n \ge 1}$ interpolating $((S_n - 1)n, (S_{n-1} - 1)n)$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2106.01983v1`) | Lean Module | Key Declarations (`Papers.arxiv_2106_01983`) |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2106_01983.lean` | Re-exports all four modules below |
| §0 Introduction (`SectionGoal`) & §1 $\Gamma(x)$ and $\sigma_n$ (`SecSequence`, `EqSigmaN`–`EqGM`) | `Papers/arxiv_2106_01983/GammaRootSeries.lean` | `factorialRoot`, `minFactorialGePow`, `eq_minFactorialGePow_iff`, `sigmaSeq`, `logGammaDiv`, `gammaRoot`, `log_Gamma_eq_tsum`, `mul_deriv_logGammaDiv_eq_tsum`, `trigammaTail`, `deriv2_gammaRoot_neg_iff`, `tendsto_sq_mul_deriv2_logGammaDiv`, `div_add_one_lt_trigammaTail`, `trigammaTail_lt_one_sub_inv_sq`, `trigammaTail_natCast` |
| §2–§4 discrete sums (`LemmaSums`, `LemmaSimplifySums`), Gordon's trigamma bounds (`LemmaPsi`), `concavityAux`, and `[1, 18]` Stirling–digamma estimate | `Papers/arxiv_2106_01983/HarmonicTrigammaEstimates.lean` | `sum_Icc_add_sub_eq`, `eulerUpperSeq`, `sum_Icc_eulerUpperSeq_eq`, `harmonicRootDiff`, `gordon_trigamma_lower`, `gordon_trigamma_upper`, `half_add_lt_sq_mul_deriv_digamma_sub`, `sq_mul_deriv_digamma_sub_lt_half_add`, `concavityAux`, `concavityTurningPoint`, `concavityThreshold`, `trigamma_digamma_deficit_lt_one` |
| §2 $xf'(x)$ and applications to $G(x)$ (`SecXFPrimeX`, `EqHXEstimates`–`EqGDerivativeLeftRight`) & §3 $a(x)$ and $G''(x)$ (`SectionAX`, `EqAPrimeLimit`–`EqALimit`) | `Papers/arxiv_2106_01983/ScaledDerivAsymptotics.lean` | `scaledLogGammaDeriv`, `scaledDerivDeficit`, `one_sub_log_div_lt_scaledLogGammaDeriv`, `scaledLogGammaDeriv_lt_div_add_one`, `scaledDerivDeficit_natCast_eq_harmonicRootDiff`, `strictMonoOn_harmonicRootDiff`, `tendsto_deriv_gammaRoot`, `tendsto_gammaRoot_div`, `gammaRootRatioFactor`, `rescaledGammaRootDeriv`, `rescaledDerivRemainder`, `tendsto_sq_mul_deriv2_gammaRoot`, `tendsto_rescaledDerivRemainder` |
| §4 $xg(x) - x + xd(x)^2$ revisited (`SectionXGXDX2`, `PropMainPrize`, `CorEuler`, `CorEulerPolyGamma`) & §5 The main results (`SecMainResults`, `TheoremMain`, `TheoremSSequence`) | `Papers/arxiv_2106_01983/DifferenceSequences.lean` | `exists_seventeen_lt_lt_eighteen_deriv2_gammaRoot_neg`, `gammaRoot_concavity_and_limits`, `deriv2_gammaRoot_neg_of_one_le`, `natCast_mul_zeta_two_tail_add_euler_deficit_sq_lt_one`, `natCast_mul_deriv_digamma_add_euler_deficit_sq_lt`, `tendsto_and_bounds_sigmaSeq`, `rescaledSigmaSeq`, `tendsto_and_bounds_rescaledSigmaSeq`, `tendsto_rescaledSigmaSeq_sub_one_mul_natCast`, `bounds_and_tendsto_of_interpolating_rescaledSigmaSeq` |

See `## Formalization Notes` (`None.`).
