# A Simple Evaluation of a Theta Value and the Kronecker Limit Formula

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fernando Chamizo, *A simple evaluation of a theta value and the Kronecker limit formula* (`arXiv:2107.07245`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Typographical index in Lemma 2.2 (`main.tex`, line 161)**
   - **Source statement (`arXiv:2107.07245`, dated July 18, 2021)**: Line 161 writes
     $$r(n) = 4 \sum_{d \mid n} \chi(n)$$
     with $\chi(n)$ inside the sum over divisors $d \mid n$, whereas the intended classical formula (used immediately in the equivalent Dirichlet series $\sum_{n=1}^{\infty} r(n) n^{-s} = 4 \zeta(s) L(s)$ on line 163) sums $\chi(d)$ over $d \mid n$.
   - **Counterexample**: For $n = 2$, $r(2) = 4$ (from $(\pm 1, \pm 1)$), whereas $4 \sum_{d \mid 2} \chi(2) = 4 \cdot (\chi(2) + \chi(2)) = 0$; for $n = 3$, $r(3) = 0$, whereas $4 \sum_{d \mid 3} \chi(3) = 4 \cdot (\chi(3) + \chi(3)) = -8$. This is verified in `Papers.arxiv_2107_07245.sumTwoSquares_erratum_counterexample` (`Papers/arxiv_2107_07245/AuxResults.lean`).
   - **Amended formalization**: Formalized with the standard summation index $\chi(d)$ as $r(n) = 4 \sum_{d \mid n} \chi(d)$ for all $n \ge 1$ in `Papers.arxiv_2107_07245.sumTwoSquares_eq_four_mul_sum_divisors` (`Papers/arxiv_2107_07245/AuxResults.lean`).

## Source & Attribution

- **Title**: *A simple evaluation of a theta value and the Kronecker limit formula*
- **Author(s)**: Fernando Chamizo
- **Copyright**: Copyright © 2021 Fernando Chamizo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.07245 (`arXiv:2107.07245v2`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, and theorems in `main.tex` (`arXiv:2107.07245`, dated July 18, 2021) under standard Lean axioms:

1. **Auxiliary Results (Section 2)**:
   - The specialized Jacobi triple product identity $\sum_{n \in \mathbb{Z}} q^{n^2} = \prod_{n=1}^{\infty} (1 - q^{2n})(1 + q^{2n-1})^2$ for $\lVert q \rVert < 1$ (Lemma 2.1).
   - The sum-of-two-squares representation count formula $r(n) = 4 \sum_{d \mid n} \chi(d)$ for $n \ge 1$ (repaired from the typographical $\chi(n)$ in `main.tex` line 161; see `## Formalization Notes`) and the Dirichlet series identity $\sum_{n=1}^{\infty} r(n) n^{-s} = 4 \zeta(s) L(s, \chi)$ for $\operatorname{Re} s > 1$ (Lemma 2.2).
2. **Kronecker's First Limit Formula (Section 3, Proposition 3.1)**:
   - Real-variable integral $f(s) = -\int_{-\infty}^{\infty} Q(x, 1)^{-s}\,dx$, evaluation $f(1) = -2\pi / \sqrt{D}$, derivative $f'(1) = -(4\pi / \sqrt{D})\log\sqrt{a/D}$, and limit $L_2 = -\log\sqrt{a/D}$.
   - Horizontal strip cotangent contour representation of $\zeta(s, Q) - 2 a^{-s}\zeta(2s) + 2\zeta(2s - 1)f(s)$ along $\operatorname{Im} z = \varepsilon$, Fourier expansion of $i \cot(\pi n z) - 1$, upper half-plane residue evaluation, and $L_1 = -\log \lVert \eta(z_Q) \rVert^2$, yielding
     $$\lim_{s \to 1^+} \left(\frac{\sqrt{D}}{4\pi}\zeta(s, Q) - \zeta(2s - 1)\right) = \log \frac{\sqrt{a/D}}{\lvert \eta(z_Q) \rvert^2}.$$
3. **Logarithmic Hyperbolic-Secant Integral (Section 3, Lemma 3.2)**:
   - Contour integration of $i \sec(2\pi z) \log\Gamma(1/2 + z)$ on vertical strips $\lvert \operatorname{Re} z \rvert < 1/2$, proving $\exp(I) = (\Gamma(3/4) / \Gamma(1/4))\sqrt{2\pi}$ where $I = \frac{1}{\pi}\int_0^{\infty} \frac{\log t}{\cosh t}\,dt$.
4. **Special Value of Jacobi's Theta Function at $i$ (Section 1 & Section 3, Theorem 1.1)**:
   - Product relation $\theta(z) = \eta(z/2 + 1/2)^2 / \eta(z + 1)$, lattice equivalence $\zeta(s, x^2 + y^2) = \zeta(s, 2x^2 - 2xy + y^2)$, Laurent cancellation $\lim_{s \to 1^+} (\zeta(s) - 2\Gamma(s)\zeta(2s - 1)) = 0$, differentiation under the integral sign $\left.\frac{d}{ds}\right|_{s=1}(\Gamma(s)L(s, \chi)) = \frac{\pi}{2} I$, and both equalities of Theorem 1.1:
     $$\theta(i) = (2\pi)^{-1/4}\sqrt{\frac{\Gamma(1/4)}{\Gamma(3/4)}} = \frac{\Gamma(1/4)}{\pi^{3/4}\sqrt{2}}.$$

## Module Structure

| Source Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Lemma 2.1 & Lemma 2.2 | `Papers/arxiv_2107_07245/AuxResults.lean` | `chi4`, `jacobiTripleProduct_unitDisk`, `sumTwoSquaresCount`, `sumTwoSquares_erratum_counterexample`, `sumTwoSquares_eq_four_mul_sum_divisors`, `hasSum_sumTwoSquares_div_cpow`, `tsum_sumTwoSquares_mul_cpow_neg` |
| Section 3, Proposition 3.1 setup & `L₂` | `Papers/arxiv_2107_07245/KroneckerAux.lean` | `formRoot`, `epsteinZeta`, `summable_epsteinZeta`, `kroneckerF`, `kroneckerF_one`, `hasDerivAt_kroneckerF_one`, `tendsto_kronecker_L2` |
| Section 3, lines 275–296 (cotangent contour) | `Papers/arxiv_2107_07245/KroneckerContour.lean` | `kroneckerG`, `differentiableOn_kroneckerG`, `exists_norm_kroneckerG_le`, `kronecker_cotangent_sum` |
| Section 3, Proposition 3.1 | `Papers/arxiv_2107_07245/KroneckerLimit.lean` | `kronecker_L1`, `kroneckerLimitFormula` |
| Section 3, Lemma 3.2 | `Papers/arxiv_2107_07245/GammaIntegral.lean` | `gammaCoshLogIntegral`, `integrableOn_log_div_cosh_Ioi`, `exp_gammaCoshLogIntegral`, `gammaCoshLogIntegral_eq` |
| Section 1 & Section 3, Theorem 1.1 | `Papers/arxiv_2107_07245/MainTheorem.lean` | `jacobiTheta_eq_eta_sq_div_eta`, `epsteinZeta_square_eq_alt`, `norm_eta_ratio_half_one_add_I`, `jacobiTheta_I_eq_sqrt_two_mul_norm_eta_I`, `tendsto_riemannZeta_sub_two_mul_Gamma_mul`, `Gamma_mul_LFunction_chi4_eq_integral`, `hasDerivAt_Gamma_mul_LFunction_chi4_one`, `jacobiTheta_I_eq`, `jacobiTheta_I_eq_gamma` |
| Umbrella re-export | `Papers/arxiv_2107_07245.lean` | Re-exports all modules above |
