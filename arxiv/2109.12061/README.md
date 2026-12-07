# Computing the Barnes $G$-Function and the Gamma Function in the Entire Complex Plane (`arXiv:2109.12061v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of Alexey Kuznetsov's paper on computing the logarithms of the gamma function $\log \Gamma(z)$ and the Barnes $G$-function $\log G(z)$ across the slit complex plane $\mathbb{C} \setminus (-\infty, 0]$ via exponential-sum approximations obtained from two-point Padé approximation, strip shift recurrences, reflection formulas, and Debye-series dilogarithm evaluation.

## Formalization Notes

1. **Section 3, Remark 1 (`Barnes_G_function_revision2.tex`, line 485, `arXiv:2109.12061v2`) — Exponent in the $z \to 1^+$ asymptotic error bound for $\ln(\Gamma(z)) - \ln(\widehat{\Gamma}(z))$**

   - **Compiled source statement**: Remark 1 states that because $\Phi(z) = -\Psi'(z)$ matches the first $N_1 - 1$ Taylor coefficients of $F(z)$ at $z = 0$, as $z \to 1^+$:
     $$\ln(\Gamma(z)) - \ln(\widehat{\Gamma}(z)) = O((z - 1)^{N_1 - 1}), \qquad \ln(G(z)) - \ln(\widehat{G}(z)) = O((z - 1)^{N_1 - 1}).$$
   - **Note**: By Proposition 1 and Proposition 2,
     $$\ln(\Gamma(z)) - \ln(\widehat{\Gamma}(z)) = \Phi'(z - 1) - F'(z - 1) = \int_0^\infty e^{-(z - 1)x} x^2 (f(x) - \phi(x))\,dx.$$
     When $\phi$ matches the first $N_1$ moments $\mu_0, \dots, \mu_{N_1 - 1}$ of $f$, $\Phi(w) - F(w) = O(w^{N_1 - 1})$ as $w = z - 1 \to 0^+$. Differentiating once with respect to $w$ reduces the exponent by $1$, yielding
     $$\ln(\Gamma(z)) - \ln(\widehat{\Gamma}(z)) = O((z - 1)^{N_1 - 2}) \quad (N_1 \ge 2),$$
     whose leading constant as $z \to 1^+$ is $\int_0^\infty x^{N_1} (f(x) - \phi(x))\,dx = \mu_{N_1} - N_1! \sum_{j=1}^p c_j \lambda_j^{-N_1 - 1}$, which need not vanish because moment matching is enforced only for $n \le N_1 - 1$. By contrast, the second identity $\ln(G(z)) - \ln(\widehat{G}(z)) = (F(z - 1) - \Phi(z - 1)) - (z - 1)(F'(z - 1) - \Phi'(z - 1)) = O((z - 1)^{N_1 - 1})$ holds as stated because the $(z - 1)$ factor restores one power of $(z - 1)$.
   - **Compiling Lean counterexample**: For the Table 1 parameter choice $p = 1$, $N_1 = 2$, $N_2 = 0$ (`cTable120 = ![μ₀² / μ₁]`, `lamTable120 = ![μ₀ / μ₁]` in `Papers/arxiv_2109_12061/AsymptoticRate.lean`), `(cTable120, lamTable120)` solves the two-point Padé linear system (`twoPointPade_table120_sol`) with $\mathrm{Re}(\lambda_0) > 0$ (`re_lamTable120_pos`) and matches moments $\mu_0, \mu_1$ (`moments_table120_eq`). As $x \to 1^+$, $\ln(\Gamma(x)) - \ln(\widehat{\Gamma}(x)) \to \mu_2 - 2\mu_1^2 / \mu_0 \ne 0$, giving a counterexample to $O((x - 1)^{2 - 1})$ (`not_isBigO_logGamma_sub_approxLogGamma_nhdsGT_one_table1`).
   - **Sharp amended theorem**: Formalized in `Papers.arxiv_2109_12061.isBigO_logGamma_sub_approxLogGamma_nhdsGT_one` (`Papers/arxiv_2109_12061/AsymptoticRate.lean`), proving $\ln(\Gamma(x)) - \ln(\widehat{\Gamma}(x)) = O((x - 1)^{N_1 - 2})$ as $x \to 1^+$ for all $N_1 \ge 2$.

## Source & Attribution

- **Title**: *Computing the Barnes $G$-function and the gamma function in the entire complex plane*
- **Author(s)**: Alexey Kuznetsov
- **Copyright**: Copyright © 2021 Alexey Kuznetsov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.12061 (`arXiv:2109.12061v2`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable mathematical definitions, lemmas, propositions, remarks, and appendices in the compiled source (`Barnes_G_function_revision2.tex`, `arXiv:2109.12061v2`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 & Section 3 Lemma 1 (`Papers/arxiv_2109_12061/KernelMoments.lean`)**:
  - Defines the smooth kernel $f(x) = \frac{e^{-x}}{x^3}\left[\frac{1}{2}\coth\frac{x}{2} - \frac{1}{x} - \frac{x}{12}\right]$ (`kernelF`), extended analytically across $x = 0$ with $f(0) = -1/720$.
  - Proves Lemma 1(i) (`iteratedDeriv_kernelF_zero`): $f^{(n)}(0) = (-1)^n n! \sum_{k=0}^{\lfloor n/2 \rfloor} \frac{B_{2k+4}}{(n-2k)!(2k+4)!}$.
  - Proves the analytic Mellin transform identity $\int_0^\infty x^{s+2} f(x)\,dx = \Gamma(s)\left[\zeta(s) - \frac{1}{s-1} - \frac{1}{2} - \frac{s}{12}\right]$ on $\mathrm{Re}(s) > -3$ (`integral_cpow_mul_kernelF`) and Lemma 1(ii) exact moments $\mu_0, \mu_1, \mu_2, \mu_3$ and $\mu_n$ ($n \ge 4$) (`kernelMoment_zero` through `kernelMoment_of_four_le`).
  - Proves that neither $f$ nor $-f$ is completely monotone on $(0, \infty)$ (`kernelF_not_completely_monotone`, `neg_kernelF_not_completely_monotone`), formalizing the structural obstruction noted at the end of Section 3.
- **Section 2 Propositions 1–2 & Global Extension (`Papers/arxiv_2109_12061/LogApproximation.lean`, `Papers/arxiv_2109_12061/GlobalExtension.lean`)**:
  - Formalizes Proposition 1 (`logGamma_eq_auxF`, `logBarnesG_eq_auxF`) expressing $\log \Gamma(z)$ and $\log G(z)$ on $\mathrm{Re}(z) > 0$ in terms of $F(z) = \int_0^\infty e^{-zx} x f(x)\,dx$ and $F'(z)$.
  - Formalizes Proposition 2 (`norm_logGamma_sub_approxLogGamma_le`, `norm_logBarnesG_sub_approxLogBarnesG_le`) bounding $|\log \Gamma(z) - \log \widehat{\Gamma}(z)| \le \epsilon_1$ and $|\log G(z) - \log \widehat{G}(z)| \le \epsilon_2$ for $\mathrm{Re}(z) \ge 3/2$.
  - Formalizes the strip shift recurrences on $1/2 \le \mathrm{Re}(z) < 3/2$ (`logGamma_strip_eq`, `logBarnesG_strip_eq`), the reflection formulas for $\mathrm{Re}(z) < 1/2$ (`Complex.logGamma_reflection_of_im_pos`, `Complex.logBarnesG_reflection_of_im_pos`, and lower-half-plane conjugates), the Appendix A two-branch Debye-series dilogarithm algorithm (`polylogTwoApprox`, `norm_polylog_two_sub_polylogTwoApprox_le`), and full slit-plane error bounds (`error_extendLogGamma_le`, `error_extendLogBarnesG_le`).
- **Section 3 Two-Point Padé Approximation & Remark 1 (`Papers/arxiv_2109_12061/TwoPointPade.lean`, `Papers/arxiv_2109_12061/AsymptoticRate.lean`)**:
  - Formalizes the $2p \times 2p$ two-point Padé linear system ${\bf A}\vec{\bf x} = \vec{\bf y}$ (`twoPointPadeMatrix`, `twoPointPadeRhs`, `twoPointPadeMatrix_mulVec_eq_iff`) and proves that simple-pole partial fraction decomposition yields an exponential sum $\phi(x) = \sum_{j=1}^p c_j e^{-\lambda_j x}$ matching the first $N_1$ moments and first $N_2$ derivatives at zero (`expSum_moments_and_derivs_of_twoPointPade`).
  - Formalizes Section 3 Remark 1 (`isBigO_logGamma_sub_approxLogGamma_nhdsGT_one`, `isBigO_logBarnesG_sub_approxLogBarnesG_nhdsGT_one`, `isBigO_logGamma_sub_approxLogGamma_infty`, `isBigO_logBarnesG_sub_approxLogBarnesG_infty`), including the sharp $O((z - 1)^{N_1 - 2})$ exponent for $\log \Gamma$ as $z \to 1^+$ and an explicit counterexample at $p = 1, N_1 = 2, N_2 = 0$ from Table 1 (`not_isBigO_logGamma_sub_approxLogGamma_nhdsGT_one_table1`).
- **Section 4 & Appendix B Numerical Tables (`Papers/arxiv_2109_12061/AppendixB.lean`)**:
  - Formalizes the rational-decimal parameter tables `(lamTest3, cTest3)` for $p = N_1 = N_2 = 3$ and `(lamP15, cP15)` for $p = 15, N_1 = 22, N_2 = 8$, proving $\mathrm{Re}(\lambda_j) > 1$, pairwise node distinctness, conjugate-pair reality on $\mathbb{R}$, and certified error bounds on the Taylor derivatives at $0$ and initial moment $\mu_0$. (Heuristic numerical supremum observations over $(0, \infty)$ reported as non-rigorous in Section 4 are noted explicitly in the theorem hypotheses $\epsilon_1, \epsilon_2$ rather than asserted as unproved axioms.)

## Reusable Library Modules

- `PaperLib/Analysis/SpecialFunctions/DebyeFunction.lean`: complex Debye function $D(w) = \int_0^w \frac{u}{e^u - 1}\,du$ on $\{|w| < 2\pi\}$, even-Bernoulli asymptotics $|B_{2n}| \sim 2(2n)!(2\pi)^{-2n}$, $\mathrm{Li}_2(z) = D(-\log(1 - z))$, sharp bound $\|\log(1 - z)\| \le \pi/3$ and $O(6^{-2n})$ term decay on $\Omega_1$, and $\Omega_2 \to \Omega_1$ reflection.
- `PaperLib/Analysis/SpecialFunctions/LogBarnesG.lean`: normalized holomorphic logarithm `Complex.logBarnesG` of `AutomorphicForm.barnesG` on `Complex.slitPlane`, shift recurrence, Schwarz reflection, and reflection formulas for `TauCeti.logGamma` and `Complex.logBarnesG`.
