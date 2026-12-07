# Fractional moments (`arXiv:2110.11643`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Óscar Ciaurri, *Fractional moments* (`arXiv:2110.11643`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

Formalized counterexamples and adjusted formulations for the discrepancies below are proved in `Papers/arxiv-2110.11643/ErrataCounterexamples.lean`.

1. **Section 4, line 265 ($\zeta'(2n)$ vs. $\zeta'(-2n)$)**:
   - **Compiled source statement**:
     $$\zeta'(2n) = (-1)^n \frac{(2n)!\,\zeta(2n+1)}{2(2\pi)^{2m}}.$$
   - **Note**: The argument of $\zeta'$ is written as $2n$ instead of $-2n$ (and the exponent in the denominator is written as $2m$ instead of $2n$). At $n = 2$ (with $m = n$), $\mathrm{Re}\,\zeta'(4) = -\sum_{k=1}^\infty (\ln k) k^{-4} < 0$, whereas $(-1)^2 \frac{4!\,\mathrm{Re}\,\zeta(5)}{2(2\pi)^4} > 0$ (`erratum_deriv_riemannZeta_two_mul_counterexample`).
   - **Formalization**: For all integers $n \ge 1$,
     $$\mathrm{Re}\,\zeta'(-2n) = (-1)^n \frac{(2n)!\,\mathrm{Re}\,\zeta(2n+1)}{2(2\pi)^{2n}}$$
     (`erratum_deriv_riemannZeta_neg_two_mul_repair`).

2. **Section 5, line 345, Footnote 1 (missing Bernoulli number weight $B_k$)**:
   - **Compiled source statement**:
     $$\sum_{k=0}^{m} \binom{m+1}{k} = \begin{cases} 1, & m = 0, \\ 0, & m \ne 0. \end{cases}$$
   - **Note**: The factor $B_k$ is omitted from the summand. At $m = 1$, $\sum_{k=0}^1 \binom{2}{k} = 3 \ne 0$ (`erratum_sum_choose_counterexample`).
   - **Formalization**: Including the Bernoulli number $B_k$ gives the standard recurrence identity
     $$\sum_{k=0}^{m} \binom{m+1}{k} B_k = \begin{cases} 1, & m = 0, \\ 0, & m \ne 0 \end{cases}$$
     for all $m \in \mathbb{N}$ (`erratum_sum_choose_mul_bernoulli_repair`).

3. **Section 5, line 446 (closed-form expression for $a_1$)**:
   - **Compiled source statement**:
     $$a_1 = -\frac{1}{4} + \frac{\zeta'(2)}{2\pi^2} + \frac{1}{3}\log\sqrt{2\pi} - \frac{\gamma}{12}.$$
   - **Note**: Substituting $B_2 = \frac{1}{6}$, $\zeta(2) = \frac{\pi^2}{6}$, and $\log(2\pi) = 2\log\sqrt{2\pi}$ into equation `(6)` at $n = 1$ yields $-\frac{1}{6}\log\sqrt{2\pi}$ with no $-\frac{1}{4}$ term. Equating the compiled formula with the true value of $a_1$ implies $\log(2\pi) = 1$, contradicting $2\pi > 6 > e$ (`erratum_bernoulliLogGammaSeq_one_counterexample`).
   - **Formalization**:
     $$a_1 = \frac{\mathrm{Re}\,\zeta'(2)}{2\pi^2} - \frac{1}{6}\log\sqrt{2\pi} - \frac{\gamma}{12}$$
     (`erratum_bernoulliLogGammaSeq_one_repair`).

## Source & Attribution

- **Title**: *Fractional moments*
- **Author(s)**: Óscar Ciaurri
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2110.11643 (`arXiv:2110.11643v1`); arXiv math.CA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every compiled definition, lemma, proposition, theorem, corollary, and remark in `main.tex` (up to `\end{document}`, lines 1–707):

- **Section 1 & Section 2 (`Defs.lean`, `MainLemma.lean`)**: The $k$-th fractional moment operator $I_k f = \int_0^1 x^k f(\{1/x\})\,dx$, its harmonic subinterval decomposition, positive-integer evaluations of the polygamma functions $\psi^{(m)}$, the main $(k + 2)$-fold integration-by-parts identity (`Lemma 1`), and Furdui's shifted zeta-series representations for monomial fractional moments.
- **Section 3 (`Trigonometric.lean`)**: Evaluation of $\int_0^1 \sin(2\pi x)\log\Gamma(x + 1)\,dx$ and $\int_0^1 \cos(2\pi x)\log\Gamma(x + 1)\,dx$ (`Lemma 2`) in terms of the cosine and sine integrals $\mathrm{Ci}(2\pi)$ and $\mathrm{Si}(2\pi)$, together with closed forms for the trigonometric fractional moments $\mathcal{S}_{2n}$, $\mathcal{S}_{2n+1}$, $\mathcal{C}_{2n}$, and $\mathcal{C}_{2n+1}$ (`Theorem 1`).
- **Section 4 (`Bernoulli.lean`)**: Espinosa–Moll moments $a_n = \int_0^1 B_n(x)\log\Gamma(x)\,dx$, shifted moments $b_n = \int_0^1 B_n(x)\log\Gamma(x + 1)\,dx$ (`Lemma 3`), and closed forms for the Bernoulli fractional moments $J_k^n$ across all three regimes $k \ge n$, $k = n - 1$, and $0 \le k \le n - 2$ (`Theorem 2`).
- **Section 5 (`Monomial.lean`)**: Monomial $\log\Gamma(x + 1)$ integrals (`Lemma 4`), finite factorial-ratio summation identities (`Lemma 5`), closed forms for $\mathcal{C}_k^m$ across all three regimes (`Theorem 3`), shifted zeta-series identities (`Corollary 1` and the special cases $k = m - 2, m - 3$), Hermite fractional-part integrals, and Furdui's double integral over $(0, 1]^2$.
- **Section 6 (`SymmetricBeta.lean`, `SymmetricBetaMoments.lean`)**: Alternating binomial-ratio sums (`Lemma 6`), Bernoulli polynomial expansions of $f_m(x) = x^m(1 - x)^m$ (`Lemma 7`), derivative expansions and Bernoulli representations of shifted Legendre polynomials $P_m(2x - 1)$, binomial-ratio sums (`Lemma 8`), endpoint derivatives of $f_m$, and closed forms for $\mathcal{I}_k^m$ across all four regimes $k \ge 2m$, $k = 2m - 1$, $m \le k \le 2m - 2$, and $0 \le k \le m - 1$ (`Theorem 4`).
- **Statement Discrepancies (`ErrataCounterexamples.lean`, `## Formalization Notes`)**: Formal counterexamples and adjusted formulations for three minor formula discrepancies in the source preprint.

## Module Layout

- `Papers/arxiv_2110_11643.lean`: Root export module.
- `Papers/arxiv_2110_11643/Defs.lean`: Fractional moment operator $I_k f$, subinterval decomposition, $\alpha_n$, and polygamma values at positive integers.
- `Papers/arxiv_2110_11643/MainLemma.lean`: Main integration-by-parts lemma (`Lemma 1`) and Furdui zeta-series identities.
- `Papers/arxiv_2110_11643/Trigonometric.lean`: Trigonometric $\log\Gamma(x + 1)$ integrals (`Lemma 2`) and fractional moments $\mathcal{S}_k$, $\mathcal{C}_k$ (`Theorem 1`).
- `Papers/arxiv_2110_11643/Bernoulli.lean`: Bernoulli polynomial derivatives, Espinosa–Moll sequences $a_n$, $b_n$ (`Lemma 3`), and Bernoulli fractional moments $J_k^n$ (`Theorem 2`).
- `Papers/arxiv_2110_11643/Monomial.lean`: Monomial $\log\Gamma(x + 1)$ integrals (`Lemma 4`), factorial-ratio sums (`Lemma 5`), monomial fractional moments $\mathcal{C}_k^m$ (`Theorem 3`), zeta-series corollaries, Hermite integrals, and Furdui's double integral.
- `Papers/arxiv_2110_11643/SymmetricBeta.lean`: Symmetric beta polynomials $f_m(x) = x^m(1 - x)^m$, alternating binomial-ratio sums (`Lemma 6`), Bernoulli polynomial expansions (`Lemma 7`), and shifted Legendre polynomial identities.
- `Papers/arxiv_2110_11643/SymmetricBetaMoments.lean`: Binomial-ratio sums (`Lemma 8`), endpoint derivatives of $f_m$, and symmetric beta fractional moments $\mathcal{I}_k^m$ (`Theorem 4`).
- `Papers/arxiv_2110_11643/ErrataCounterexamples.lean`: Counterexamples and adjusted formulations for the three discrepancies in `## Formalization Notes`.
- `PaperLib/Analysis/SpecialFunctions/LogGammaBernoulli.lean`: Reusable library module establishing Kummer's cosine Fourier integrals of $\log\Gamma$, the cosine-integral representation, $\zeta'(-2n)$, Dirichlet series of $-\mathrm{Re}\,\zeta'(k)$, and the Espinosa–Moll Bernoulli polynomial moments of $\log\Gamma$.
