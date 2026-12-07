# Functional Relations for Hyperbolic Cosecant Series (`arXiv:2102.08676`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Buzzegoli, *Functional relations for hyperbolic cosecant series* (`arXiv:2102.08676`, `arXiv:2102.08676v1`).

All definitions, intermediate lemmas, propositions, theorems, corollaries, explicit low-order evaluations, and statement-discrepancy counterexamples are formalized in `namespace Papers.arxiv_2102_08676` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture hypotheses.

## Formalization Notes

**Paper**: M. Buzzegoli, *Functional relations for hyperbolic cosecant series*, `arXiv:2102.08676` (`arXiv:2102.08676v1`, 17 Feb 2021).

Below we record mathematical statement discrepancies encountered in the compiled LaTeX source `main.tex` (`arXiv:2102.08676v1`), together with the corresponding repaired Lean 4 theorems and counterexample witnesses in `namespace Papers.arxiv_2102_08676`.

---

### 1. Coefficient of $\sigma \phi^{2m+1}$ in Theorem 1.4, Eq. (1.6)

- **Compiled location**: Section 1, Theorem 1.4, Eq. (1.6) (`main.tex` lines 203–222), and Section 5 (`main.tex` lines 1804, 2062 (Eq. (5.15)), and 2085).
- **Printed statement**: The odd-power non-analytic term on the right-hand side of the functional equation for $S_{2m+2}(\phi)$ is written as $(-1)^{m+1} \frac{4\sigma}{m+2} \phi^{2m+1}$.
- **Analysis**: In the Lambert-series derivation (Eq. (5.15), line 2062), this term arises solely from the $i = 0$ pole contribution $-\frac{\delta_{i,0}}{2\sigma\phi}$ of $\mathcal{L}_{e^{-\sigma\phi}}(2i+1)$ multiplied by $\frac{(2\phi)^{2m+2}}{(2m+1)!} c_1^{(m)}$ with $c_1^{(m)} = (-1)^m (m!)^2$, which equals
  $$(-1)^{m+1} \frac{2^{2m+1} (m!)^2}{(2m+1)!} \sigma \phi^{2m+1}$$
  (and likewise from iterating Prudnikov's reduction formula $\prod_{j=1}^m \frac{-2j}{2j+1}$ on $\int \sinh^{-(2m+2)}(y)\,dy = -2$ at line 1804). The rational factor $\frac{2^{2m+1}(m!)^2}{(2m+1)!}$ coincides with $\frac{4}{m+2}$ for $m = 0$ ($2 = 2$) and $m = 1$ ($4/3 = 4/3$), so the explicit $S_2$ and $S_4$ equations in lines 1843–1864 and 2147–2156 hold verbatim, whereas for $m = 2$ it equals $\frac{16}{15} \neq 1 = \frac{4}{2+2}$.
- **Lean repair & counterexample**: `hyperbolicSeries_functional_relation` and `hyperbolicSeries_sub_asymp_lambert_eq` prove the general identity for all $m \ge 0$, `hyperbolicSeries_functional_relation_printed_of_le_one` verifies verbatim agreement for $m \le 1$, and `not_exists_poly_hyperbolicSeries_printed_functional_relation_two` proves that at $m = 2$ no family of polynomials $P : \mathrm{Fin}\, 3 \to \mathbb{C}[X]$ satisfies the printed $\frac{4\sigma}{m+2}$ equation on $\mathrm{Re}(\phi) \neq 0$.

---

### 2. Powers of $\phi$ in Proposition 2.2

- **Compiled location**: Section 2, Proposition 2.2 (`main.tex` lines 312–323, and proof lines 334, 351).
- **Printed statement**: $S_{2m+2}^{(\gamma)}(\phi) = \sum_{l=0}^\gamma \binom{\gamma}{l} 2^l S_{2(m-l)+2}(\phi)$, $S_{2m+2}^{(\sinh,2p)}(\phi) = 4^p \sum_{l=0}^p \binom{p}{l} S_{2(m+l-2p)+2}(\phi)$, and $S_{2m+2}^{(\sinh,2p+1)}(\phi) = 4^p \sum_{l=0}^p \binom{p}{l} S_{2(m+l-2p)+2}^{(\sinh,1)}(\phi)$.
- **Analysis**: Because $S_{2k+2}(\phi)$ has numerator $\phi^{2k+2}$, rewriting $\frac{\phi^{2m+2}}{\sinh^{2(m-l)+2}(n\phi/2)}$ in terms of $S_{2(m-l)+2}(\phi)$ leaves a factor $\phi^{2l}$, and rewriting $\frac{\phi^{2m+2}}{\sinh^{2(m+l-2p)+2}(n\phi/2)}$ in terms of $S_{2(m+l-2p)+2}(\phi)$ (or $S_{2(m+l-2p)+2}^{(\sinh,1)}(\phi)$) leaves a factor $\phi^{4p-2l}$.
- **Lean repair & counterexamples**: `hyperbolicCoshSeries_eq_sum`, `hyperbolicSinhSeries_two_mul_eq_sum`, and `hyperbolicSinhSeries_two_mul_add_one_eq_sum` prove the exact linear reductions; `hyperbolicCoshSeries_printed_counterexample`, `hyperbolicSinhSeries_even_printed_counterexample`, and `hyperbolicSinhSeries_odd_printed_counterexample` witness inequality with the unscaled sums at $\phi = 2$.

---

### 3. Exponent Sign Condition for Unit-Circle Divergence of $\mathcal{L}_{e^{-i\theta}}(s)$

- **Compiled location**: Section 2, Proposition 2.8 (`main.tex` lines 570–573).
- **Printed statement**: For $q = e^{-i\theta}$ with $\theta > 0$ real, the Lambert series $\mathcal{L}_q(s)$ of Definition 1.1 ($s \in \mathbb{R}$) diverges.
- **Analysis**: Divergence holds whenever $s \ge 0$ and $e^{-i\theta} \neq 1$, since $|k^s / (1 - e^{-ik\theta})| \ge 1/2$ prevents the terms from tending to $0$. For sufficiently negative $s$ and badly approximable irrational $\theta / (2\pi)$, however, Diophantine lower bounds on $|1 - e^{-ik\theta}|$ make the series converge absolutely: at $\theta = 2\pi\sqrt{2} > 0$ and $s = -3$, $|1 - e^{-ik\theta}| \ge 1/k$ for all $k \ge 1$, so the summand norms are bounded by $k^{-2}$.
- **Lean repair & counterexample**: `not_summable_lambertSeries_unit_circle_of_nonneg` and `not_summable_lambertSeries_unit_circle_pos` prove divergence for all $s \ge 0$; `summable_lambertSeries_unit_circle_counterexample` proves absolute convergence (with all denominators nonzero) at $\theta = 2\pi\sqrt{2}$ and $s = -3$.

---

### 4. Boundary Indices $s = 0, j = 0$ (and Index Typo) in Lemma 4.1, Eq. (4.1)

- **Compiled location**: Section 4, Lemma 4.1, Eq. (4.1) (`main.tex` lines 1050–1061).
- **Printed statement**: The inner incomplete-Bell sums in $c_i^{(m)}$ and $d^{(m)}$ are indexed over $s = 1, \dots, i - l$ and $j = 1, \dots, l$, and the second left-hand side is written $d_{2k+1}^{(m)}$ (with $\Gamma(-m)$, $\Gamma(1-m)$, and $\psi^{(r)}(-m)$ written directly at their integer poles).
- **Analysis**: Applying Leibniz's rule to $\Gamma(z+m+1) \cdot \Gamma(z-m)^{-1}$ includes the $l = 0$ and $l = i$ terms, where the $0$-th order derivative requires $Y_{0,0} = 1$ ($j = 0$ and $s = 0$, respectively), evaluated via the removable $z \to 0$ limit (and with left-hand index $d_i^{(m)}$). Starting both inner sums at $1$ omits $l = 0$ and $l = i$; at $m = 0, i = 1$, the printed triple sum is identically $0$ for all $z \in \mathbb{C}$ whereas $c_1^{(0)} = 1$.
- **Lean repair & counterexample**: `tendsto_bell_polygamma_binomLinCoeffC` and `tendsto_bell_polygamma_binomLinCoeffD` prove the punctured-neighborhood limits with $0 \le s \le i - l$ and $0 \le j \le l$; `bell_polygamma_inner_pos_sum_eq_zero_counterexample` proves the $m = 0, i = 1$ discrepancy.

---

### 5. Parity Restriction on the Unsymmetrized Formula for $d_i^{(m)}$ in Lemma 4.1, Eq. (4.2)

- **Compiled location**: Section 4, Lemma 4.1, Eq. (4.2) (`main.tex` line 1081).
- **Printed statement**: $d_i^{(m)} = \frac{1}{i!} \sum_{j=i-1}^{2m-1} \frac{4m}{j+1} s(2m-1, j) (j+2-i)_i B_{j+1-i}(m)$.
- **Analysis**: Differentiating $(k+m-1)_{2m} + (k+m)_{2m}$ at $k = 0$ yields $2m\,(B_{j+1-i}(m) + B_{j+1-i}(m-1))$ in each summand (used explicitly in the second line of Corollary 4.2). By Bernoulli reflection $B_r(1-x) = (-1)^r B_r(x)$ and the vanishing of odd $d_{2k+1}^{(m)}$, this simplifies to $4m\, B_{j+1-i}(m)$ for even $i = 2k \ge 2$, whereas for odd $i$ the two terms cancel rather than double: at $m = 1, i = 1$, $d_1^{(1)} = 0$ while the unsymmetrized sum equals $2$.
- **Lean repair & counterexample**: `binomLinCoeffD_two_mul_eq_sum_stirling_bernoulli` (even $i = 2k \ge 2$) and `binomLinCoeffD_eq_sum_stirling_bernoulli_symm` (general $i \ge 1$); `binomLinCoeffD_printed_odd_counterexample` witnesses $0 \neq 2$ at $m = 1, i = 1$.

---

### 6. Zeroth-Derivative Constant $-B_{j+1}$ in Corollary 4.2, Eq. (4.6) and Proposition 4.3, Eq. (4.7)

- **Compiled location**: Section 4, Corollary 4.2, Eq. (4.6) (`main.tex` lines 1189–1202) and Proposition 4.3, Eq. (4.7) (`main.tex` lines 1210–1226).
- **Printed statement**: Corollary 4.2 states the first vanishing sum for all $0 \le i \le m$, and Proposition 4.3 states the odd-order reduction of $B_{2n}^{(2m+1)}(m)$ for all $0 \le n \le m$, without $-B_{j+1}$.
- **Analysis**: In $(x)_N = \sum_{j=0}^{N-1} \frac{N}{j+1} s(N-1, j) (B_{j+1}(x) - B_{j+1})$ (`main.tex` line 1152), differentiating $r \ge 1$ times annihilates $-B_{j+1}$, but at $r = 0$ ($i = 0$ in the first identity of Corollary 4.2, and $n = m \ge 1$ where $2m - 2n = 0$ in the second identity of Proposition 4.3) the constant $-B_{j+1}$ remains. Omitting $-B_{j+1}$ yields $-1/2 \neq 0$ at $m = 0, i = 0$ in Corollary 4.2 and yields $1/6 \neq 0 = B_2^{(3)}(1)$ at $m = 1, n = 1$ in Proposition 4.3.
- **Lean repair & counterexamples**: `sum_stirling_bernoulli_even_eq_zero` ($i \ge 1$), `sum_stirling_bernoulli_even_zero_repaired` ($i = 0$), `higherOrderBernoulli_odd_order_eq_sum_stirling` ($n < m$), and `higherOrderBernoulli_odd_order_diag_eq_sum_stirling` ($n = m \ge 1$); counterexamples `sum_stirling_bernoulli_even_zero_counterexample` and `higherOrderBernoulli_odd_order_eq_sum_stirling_diag_counterexample`.

---

### 7. Harmonic Index and Prefactor in Proposition 4.4, Eq. (4.9) and $d_6^{(m)}$

- **Compiled location**: Section 4, Proposition 4.4, Eq. (4.9) (`main.tex` line 1254, and proof display line 1315).
- **Printed statement**: $B_{2m-6}^{(2m+1)}(m) = \frac{(-1)^{m+1} 6!(2m-6)!}{2(2m)!} ((m-1)!)^2 \bigl((H_m^{(2)})^2 - H_m^{(4)}\bigr)$ and $d_6^{(m)} = (-1)^{m+1} 2 ((m-1)!)^2 \bigl((H_m^{(2)})^2 - H_m^{(4)}\bigr)$.
- **Analysis**: Because $(2m)!\, P_{\mathrm{even}}^{(m)}(X) = 2X \prod_{j=1}^{m-1} (X^2 - j^2)$, its reciprocal-square power sums run over $1 \le j \le m - 1$ rather than $1 \le j \le m$ (giving $H_{m-1}^{(2)}$ and $H_{m-1}^{(4)}$, consistent with $B_{2m-4}^{(2m+1)}(m)$ on line 1253), and the elementary symmetric identity $e_2 = \frac{1}{2}((H_{m-1}^{(2)})^2 - H_{m-1}^{(4)})$ cancels the factor $2$ in $d_6^{(m)}$, giving $d_6^{(m)} = (-1)^{m+1} ((m-1)!)^2 \bigl((H_{m-1}^{(2)})^2 - H_{m-1}^{(4)}\bigr)$.
- **Lean repair & counterexamples**: `higherOrderBernoulli_odd_order_sub_six_eval` and `binomLinCoeffD_six`; counterexamples `higherOrderBernoulli_odd_six_printed_counterexample` and `binomLinCoeffD_six_printed_counterexample` at $m = 3$.

---

### 8. Zeroth-Order Faà di Bruno Term $s = 0$ in Proposition 4.5, Eq. (4.11) and Appendix A, Eq. (A.7)

- **Compiled location**: Section 4, Proposition 4.5, Eq. (4.11) (`main.tex` lines 1331–1340) and Appendix A, Eq. (A.7) (`main.tex` lines 2534–2544).
- **Printed statement**: The incomplete-Bell-polynomial sum runs over $s = 1, \dots, n$ in Eq. (4.11) (applied at $n = 0$ in Corollary 4.6) and over $s = 1, \dots, 2m + 2 - k$ for $0 \le k \le 2m + 2$ in Eq. (A.7).
- **Analysis**: For $n \ge 1$, $Y_{n,0} = 0$ so starting at $s = 1$ agrees with starting at $s = 0$; at order $0$ ($n = 0$ in Eq. (4.11), and $k = 2m + 2$ in Eq. (A.7)), however, $Y_{0,0} = 1$ whereas $\sum_{s=1}^0 (\cdots) = 0$. Including $s = 0$ (or separating $k = 2m + 2$) restores equality for all $n \ge 0$ and all $m \ge 0$.
- **Lean repair & counterexamples**: `higherOrderBernoulli_eval_eq_sum_range_incompleteBellPoly` (all $n \ge 0$), `higherOrderBernoulli_eval_eq_sum_incompleteBellPoly` ($n \ge 1$), `hyperbolicBernoulliPoly_eval_eq_faaDiBruno_sum`, and `hyperbolicBernoulliPoly_eval_eq_faaDiBruno_const_add_sum`; counterexamples `higherOrderBernoulli_zero_ne_pos_incompleteBellPoly_sum` and `faaDiBruno_truncated_sum_ne_hyperbolicBernoulliPoly_eval_zero`.

---

### 9. Asymptotic Expansion of $S_{2m+2}(\phi)$ and Divergence of $A_{2m+2}^{(\sinh,1)}(\phi)$ in Proposition 5.2, Eqs. (5.8)–(5.9)

- **Compiled location**: Section 5, Proposition 5.2, Eqs. (5.8) and (5.9) (`main.tex` lines 1875–1900 and 1930–1968).
- **Printed statement**: $S_{2m+2}(\phi) \sim A_{2m+2}(\phi)$ and $S_{2m+2}^{(\sinh,1)}(\phi) \sim A_{2m+2}^{(\sinh,1)}(\phi)$ at $\phi = 0$, describing both $A_{2m+2}$ and $A_{2m+2}^{(\sinh,1)}$ as polynomials and writing $A_{2m+2}^{(\sinh,1)}(\phi)$ with an infinite sum $\sum_{k=0}^\infty$.
- **Analysis**:
  1. In Eq. (5.11) (line 1930) for $s = 2i + 1$, the $k = 0$ summand ($B_1 B_0 / (1 \cdot 0!) \cdot \phi = -\frac{1}{2}\phi$ when $i = 0$, i.e. $s = 1$) is nonzero, contributing $-\frac{1}{2}\phi$ to $\psi^{(1)}_{e^{-\phi}}(1)$ (corresponding to the $-\delta_{i,0}/(2\sigma\phi)$ term of $\mathcal{L}_{e^{-\sigma\phi}}(1)$) and hence contributing $(-1)^{m+1} \frac{2^{2m+1}(m!)^2}{(2m+1)!}\sigma\phi^{2m+1}$ to $S_{2m+2}(\phi)$ (consistent with `main.tex` lines 250–252 and Eq. (5.15)), whereas the $k = 1$ summand produces $+\frac{B_{2i+2}}{2(2i+2)}\phi^{2i+2}$ (which the paper retained). Subtracting $A_{2m+2}(\phi)$ alone leaves an $O(\phi^{2m+1})$ term rather than an all-orders expansion; at $m = 0$, $(S_2(x) - A_2(x))/x \to -2$ as $x \to 0^+$.
  2. In Eq. (5.9), the even-Bernoulli coefficients $\frac{B_{2i+2k} B_{2k}}{(2i+2k)(2k)!}$ grow factorially as $k \to \infty$, so the infinite $k$-series diverges for every $\phi \neq 0$; truncated at $K$ terms, its partial sums provide a genuine all-orders sectorial Poincaré asymptotic expansion of $S_{2m+2}^{(\sinh,1)}(\phi)$ on open double sectors avoiding the imaginary axis.
- **Lean repair & counterexamples**: `hyperbolicSeries_sub_asymp_repaired_isLittleO`, `hyperbolicSeries_sub_asympPolyA_isBigO`, and `hyperbolicSinhSeries_one_sub_asympSinhPartialSum_isBigO`; counterexamples `tendsto_hyperbolicSeries_zero_sub_asympPolyA_div`, `not_summable_asympSinh_series_of_ne_zero`, and `not_tendsto_asympSinhPartialSum_one_of_ne_zero`.

---

### 10. Leading Power of $\pi$ in the Explicit Formula for $\mathcal{S}_0^{(2)}(\phi)$

- **Compiled location**: Section 5, explicit transition-polynomial list (`main.tex` line 2122).
- **Printed statement**: $\mathcal{S}_0^{(2)}(\phi) = -\frac{2\phi^6}{15\pi^6} - \frac{2\phi^4}{3} - \frac{8\pi^2\phi^2}{15}$.
- **Analysis**: In Eq. (5.17) at $m = 2, k = 0$, the $\phi^6$ term comes from $i = 0$, where $(2\pi)^2 \mathcal{B}_0^{(0)} = 4\pi^2 \cdot \frac{1}{64\pi^4} = \frac{1}{16\pi^2}$, yielding $-\frac{2^6}{5!} \cdot 4 \cdot \frac{1}{16\pi^2} \phi^6 = -\frac{2\phi^6}{15\pi^2}$ rather than $-\frac{2\phi^6}{15\pi^6}$.
- **Lean repair & counterexample**: `eval_hyperbolicTransitionPoly_two_zero` and `hyperbolicTransitionPoly_two_zero_printed_counterexample`.

## Source & Attribution

- **Title**: *Functional relations for hyperbolic cosecant series*
- **Author(s)**: M. Buzzegoli
- **Copyright**: Copyright © 2021 M. Buzzegoli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.08676 (`arXiv:2102.08676`, `arXiv:2102.08676v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Overview

The formalization exports `Papers/arxiv-2102.08676.lean` across nine modules:

- **`Papers/arxiv-2102.08676/BinomialCoeffs.lean`**: Binomial symmetries, the odd and even binomial polynomials $P_{\mathrm{odd}}^{(m)}, P_{\mathrm{even}}^{(m)} \in \mathbb{Q}[X]$ of Lemma 2.4 (`lem:oddbinomial`), and the rational linearity coefficients $c_i^{(m)}$ and $d_i^{(m)}$ of Definition 2.5 (`def:coeffbinc`).
- **`Papers/arxiv-2102.08676/LambertSeries.lean`**: The real-part sign $\sigma = \mathrm{sgn}(\mathrm{Re}(\phi))$, the Lambert series $\mathcal{L}_q(s)$ (`def:Lambertserie`), complex analyticity on $|q| < 1$ (`prop:analLamb`), unit-circle divergence for $s \ge 0$, and an absolute-convergence counterexample at $\theta = 2\pi\sqrt{2}, s = -3$.
- **`Papers/arxiv-2102.08676/HyperbolicSeries.lean`**: The hyperbolic cosecant series $S_{2m+2}(\phi)$, $S_{2m+2}^{(\gamma)}(\phi)$, and $S_{2m+2}^{(\sinh,\gamma)}(\phi)$ (`def:baseserie`), linear reductions (`prop:redundant`), negative-binomial exponential series (`lem:expseries`), finite Lambert-series decompositions (`prop:LambertRel`), complex analyticity off the imaginary axis, origin evaluations via $\zeta(2m+2)$ and $B_{2m+2}$, and real-axis continuity (`prop:analseries`).
- **`Papers/arxiv-2102.08676/GammaBernoulli.lean`**: Complex exponential generating functions of ordinary and generalized Bernoulli polynomials (`def:bernpoly`), Luke's finite Gamma-ratio expansion (`thm:gammaratiorepgen`), even/odd Gamma-ratio specializations (`prop:gammaratiorep`), special zeros $B_{2m}^{(2m+1)}(m) = 0$ (`lemma:ZerosGenBer`) and the convolution identity (`eq:IdentZeros`), incomplete-Bell-polynomial (`prop:RelOrdGenBer`) and Elezović recurrences with closed forms up to $n = 10$ (`cor:SpecialValuesGenBer`), the Ramanujan, generalized Ramanujan, hyperbolic Bernoulli $\mathcal{B}_{2m+2}$, and asymptotic $A_{2m+2}$ polynomials with $A_{2m+2} = \mathcal{B}_{2m+2}$ (`prop:AltPolB`), zeros at $\pm 2\pi i$, and Appendix A residue and Faà di Bruno evaluations (`sec:residue`).
- **`Papers/arxiv-2102.08676/BernoulliIdentities.lean`**: Derivative and punctured Gamma-ratio formulas for $c_i^{(m)}$ and $d_i^{(m)}$ (`eq:CoeffCDDervGamma`), generalized-Bernoulli closed forms (`prop:relCBernGen`, `prop:LambertRel_Intro`), Faà di Bruno polygamma and signed-Stirling ordinary-Bernoulli expansions (`lemma:relCBernGen`), vanishing Stirling–Bernoulli sums (`cor:VanishingBernSum`), reductions of $B_{2n}^{(2m+2)}(m+1)$ and $B_{2n}^{(2m+1)}(m)$ (`Prop:GenOrdBernIdent`), and generalized harmonic special values (`Prop:BernHarmonicIdent`).
- **`Papers/arxiv-2102.08676/LambertFunctional.lean`**: Divisor-sum $q$-expansion $\mathcal{L}_q(m) = \sum_{n \ge 1} \sigma_m(n) q^n$, modular $S$-transform functional equation for $\mathcal{L}_{e^{-\phi}}(2m+1)$ (`thm:funcrelLambert`), all-orders sectorial Poincaré asymptotic expansion of $S_{2m+2}^{(\sinh,1)}(\phi)$ (`prop:AsymS`, second part), and factorial divergence of the formal $k$-series for every $\phi \neq 0$.
- **`Papers/arxiv-2102.08676/TransitionPolynomials.lean`**: Exact rational triangular inverse matrix for $c_{2j+1}^{(k)}$, positive real Lambert inversion coefficients $\mathcal{B}_k^{(i)}$ (`eq:InvertionL`), even transition polynomials $\mathcal{S}_k^{(m)}(\phi)$ of exact degree $2m + 2$ (`eq:PolSDef`), and explicit closed-form tables for $0 \le k \le m \le 3$.
- **`Papers/arxiv-2102.08676/FunctionalRelation.lean`**: Hyperbolic cotangent series bridge to $\mathcal{L}_{e^{-\phi}}(-2m-1)$, general $\gamma < m + 1$ Lambert decompositions, the modular functional relation for $S_{2m+2}(\phi)$ on $\mathrm{Re}(\phi) \neq 0$ (`thm:funcrelS`), verbatim agreement with the printed $\sigma/(m+2)$ formula for $m \le 1$, explicit evaluations of $\mathcal{B}_2, \mathcal{B}_4, \mathcal{B}_6, \mathcal{B}_8$ and the $S_2, S_4$ functional equations, and a non-degenerate complex witness at $m = 2, \phi = 1 + i$.
- **`Papers/arxiv-2102.08676/HyperbolicAsymptotics.lean`**: Imaginary-axis divergence of $S_{2m+2}(i\theta)$, all-orders double-sector Poincaré asymptotic expansion of $S_{2m+2}(\phi)$ at $\phi = 0$ (`prop:AsymS`, first part), disproofs of the printed $m = 2$ coefficient in `thm:funcrelS` and omitted linear term at $m = 0$ in `prop:AsymS`, and failure of real-analyticity of $x \mapsto \mathrm{Re}(S_{2m+2}(x))$ at $x = 0$.

Statement discrepancies in `arXiv:2102.08676v1` and their corresponding Lean repairs and counterexamples are documented in `## Formalization Notes`.
