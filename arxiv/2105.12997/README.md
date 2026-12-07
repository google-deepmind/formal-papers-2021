# A Unified Explicit Form for Difference Formulas for Fractional and Classical Derivatives

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of W. A. Gunarathna, H. M. Nasir, and W. B. Daundasekera, *"A unified explicit form for difference formulas for fractional and classical derivatives"* (`arXiv:2105.12997v1`).

## Source & Attribution

- **Title**: *A unified explicit form for difference formulas for fractional and classical derivatives*
- **Author(s)**: W. A. Gunarathna, H. M. Nasir, W. B. Daundasekera
- **Copyright**: Copyright © 2021 W. A. Gunarathna, H. M. Nasir, W. B. Daundasekera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.12997 (`arXiv:2105.12997v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, theorems, lemmas, recurrence algorithms, operation-count bounds, generator coefficient tables, compact and non-compact finite-difference formulas, boundary-value discretization systems, and the analytical stability threshold $\alpha > 4r / 3$ for $W_{2,2}(z)$ from `arXiv:2105.12997v1`. Floating-point and 300-digit empirical error tables (Tables 7 and 8) are not formalized as numeric tables, though their underlying exact solutions, discretization matrices, and stability/instability regimes are proved symbolically.
- **Formalization notes**: Typographical, boundary, and regularity/stability refinements relative to `arXiv:2105.12997v1` are documented with compiling witnesses in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Coverage | Main Contents |
| :--- | :--- | :--- |
| [`FractionalDefs.lean`](Papers/arxiv_2105_12997/FractionalDefs.lean) | Section 2 (Eqs. (1)–(9), (11)) | Whole-line Riemann–Liouville, Caputo, and Grünwald–Letnikov fractional derivatives, shifted Grünwald-type difference operators, generating series, normalized symbols, complex Weyl bridges, reflection duality, and smooth $L^1$ witness `cutoffExp`. |
| [`FractionalApprox.lean`](Papers/arxiv_2105_12997/FractionalApprox.lean) | Section 2, Proposition 1 (Eqs. (11)–(12)) | Fourier necessity $G(h) - 1 = O(h^p)$, integration by parts for iterated derivatives, and Fourier-inversion asymptotic error expansion (Eq. (12)). |
| [`VandermondeEsp.lean`](Papers/arxiv_2105_12997/VandermondeEsp.lean) | Sections 3–4 & Appendices A–B | Elementary symmetric polynomials, synthetic polynomial recurrences, column and lacunary Vandermonde determinants, explicit unified stencil weights $\beta_j = N_j / D_j$, recursive evaluation algorithms, and $O(N^2)$ operation bounds. |
| [`MillerSeries.lean`](Papers/arxiv_2105_12997/MillerSeries.lean) | Section 3 & Section 5.1 (Eq. (27)) | J. C. P. Miller power-series recurrence, closed-unit-disk root-stability and Cauchy-product factorization, and normalized symbol Taylor moment expansions. |
| [`GeneratorTables.lean`](Papers/arxiv_2105_12997/GeneratorTables.lean) | Section 2 (Table 1, Eq. (10), Table 2) & Section 5.1 (Tables 3–4) | First-base-order explicit formulas, universal $p = 1$ Grünwald collapse, Lubich BDF generators (`1 ≤ p ≤ 6`) with unit-disk stability, Nasir–Nafa second-order shifted polynomial, and symbolic generator tables (`d = 1, 2, 3`, `1 ≤ p ≤ 5`). |
| [`FiniteDifferences.lean`](Papers/arxiv_2105_12997/FiniteDifferences.lean) | Sections 5.2–5.4 (Tables 5–6) & Section 6.1 (Example 1) | Compact and non-compact finite-difference operators, Fornberg matrix bridge, polynomial exactness, truncation error expansions, Table 6 benchmark stencils, two-point BVP matrices with centrosymmetry, Example 1 (`\sin x` on `[-1, 1]`), and discrepancy witnesses. |
| [`SymbolConvergence.lean`](Papers/arxiv_2105_12997/SymbolConvergence.lean) | Sections 2–3 | Open-disk and closed-disk root-stability (`IsUnitDiskRootStable`), summability of J. C. P. Miller weights, and uniform imaginary-axis symbol approximation bounds (`exists_symbol_bound_of_open_disk`). |
| [`UnifiedFormulas.lean`](Papers/arxiv_2105_12997/UnifiedFormulas.lean) | Section 3 (Theorems 1–2, Eqs. (17), (23)–(25)) & Section 6.2 (Example 2, Eq. (34)) | Unified Vandermonde equivalence (Theorem 1, Eq. (17)), explicit stencil weights and full asymptotic error expansion (Theorem 2, Eqs. (23)–(25)), and Example 2 fractional BVP analysis including the $\alpha > 4r / 3$ threshold for $W_{2,2}(z)$. |

## Formalization Notes

All notes below pertain to the compiled text of `arXiv:2105.12997v1` and are accompanied by compiling witnesses in `Papers/arxiv_2105_12997/`.

### 1. Direction Subscript Pairing in Proposition 1 (Eqs. (7), (8), (12))

- **Compiled source statement**: In Definition 5 (Eqs. (7) and (8)), the backward-shifted operator $\Delta_{+h,p,r}^\alpha f(x) = h^{-\alpha} \sum_{k=0}^\infty w_k f(x - (k - r)h)$ approximates the left derivative $D_{x-}^\alpha f(x)$ (whose Fourier multiplier is $(i\xi)^\alpha$, matching the normalized symbol factor $\sum_k w_k \mathrm{e}^{-i\xi(k-r)} = W(\mathrm{e}^{-i\xi})\mathrm{e}^{ir\xi}$), while $\Delta_{-h,p,r}^\alpha f(x) = h^{-\alpha} \sum_{k=0}^\infty w_k f(x + (k - r)h)$ approximates the right derivative $D_{x+}^\alpha f(x)$ (whose Fourier multiplier is $(-i\xi)^\alpha$). Proposition 1 (Eq. (12)) reverses the subscript sign, pairing $\Delta_{\pm h,p,r}^\alpha$ with $D_{x\pm}^\alpha$.
- **Formalization & counterexample**: `gtgNormalizedSymbol_isBigO_of_approximatesLeftOrderAt`, `gtgNormalizedSymbol_isBigO_of_approximatesRightOrderAt`, `gtaDiffLeft_asymptotic_expansion`, and `gtaDiffRight_asymptotic_expansion` (`Papers/arxiv_2105_12997/FractionalApprox.lean`) formalize the consistent pairing $\Delta_{+h,p,r}^\alpha \leftrightarrow D_{x-}^\alpha$ and $\Delta_{-h,p,r}^\alpha \leftrightarrow D_{x+}^\alpha$. In `Papers/arxiv_2105_12997/FiniteDifferences.lean`, `erratum_prop1_direction_sign` exhibits the Schwartz function $f(x) = x \mathrm{e}^{-x^2} \in C^\infty(\mathbb{R}) \cap W^{\infty,1}(\mathbb{R})$ evaluated at $x = 0$, on which $\Delta_{+h,1,0}^1 f(0) \to {}^{RL}D_{0-}^1 f(0) = f'(0) = 1 \ne -1 = -f'(0) = {}^{RL}D_{0+}^1 f(0)$.

### 2. Summability, Analyticity, and Global Imaginary-Axis Symbol Bound in Proposition 1 (Eqs. (11)–(12))

- **Compiled source statement**: Proposition 1 characterizes order-$p$ approximation solely by $G(z) = z^{-\alpha} W(\mathrm{e}^{-z}) \mathrm{e}^{rz} = 1 + O(z^p)$ as $z \to 0$, without requiring $W(z) = \sum_{k=0}^\infty w_k z^k$ to converge on the closed unit disk, $(w_k)$ to be summable, or the Fourier symbol to satisfy a global bound along the imaginary axis.
- **Formalization & counterexample**: `gtaDiffLeft_asymptotic_expansion`, `gtaDiffRight_asymptotic_expansion`, `approximatesLeftOrderAt_of_symbol_bound`, and `approximatesRightOrderAt_of_symbol_bound` (`Papers/arxiv_2105_12997/FractionalApprox.lean`) assume summability of $(w_k)$ together with a global imaginary-axis symbol bound `hsym` ($\|\sum_k w_k \mathrm{e}^{-i\xi(k-r)} - \sum_{l=0}^m a_l (i\xi)^{\alpha+l}\| \le C |\xi|^{\alpha+m+1}$); for unified polynomial generators, both summability and `hsym` are automatically discharged from positivity at $0$ and open-unit-disk nonvanishing of $R(z) = P(z)/(1-z)^d$ in `SymbolConvergence.lean` (`exists_symbol_bound_of_open_disk`, with closed-disk specialization `exists_symbol_bound_of_unitDiskRootStable`). In `Papers/arxiv_2105_12997/FiniteDifferences.lean`, `erratum_prop1_unbounded_generator_weights` constructs the rational generator $W(z) = (z - 1)/(1 - 2z)$ whose Maclaurin weights $w_0 = -1$, $w_{k+1} = -2^k$ satisfy $z^{-1} W(\mathrm{e}^{-z}) - 1 = O(z)$ as $z \to 0^+$, yet $\sum_{k=0}^\infty w_k \mathrm{e}^{-kh}$ diverges for all $0 < h \le \ln 2$ and $\Delta_{+h,1,0}^1 b(2) \to -\infty$ along $h_m = 1/(m+1)$ for a compactly supported $C^\infty$ bump $b$ with finite stencil sums for every $h > 0$.

### 3. Product-Index Variable in Eq. (14) and Leading Error Prefactor in Eq. (15) (Proposition 2)

- **Compiled source statement**:
  - In Eq. (14), the inner product is printed as $\prod_{l=0,\, l \ne m,j}^p (\lambda - j)$ with constant factor $(\lambda - j)$ rather than $(\lambda - l)$.
  - In Eq. (15), the leading error coefficient is printed as $R = \frac{1}{p+1} \sum_{j=0}^p (\lambda - j)^{p+1} \beta_j$, omitting the factorial and $\alpha$ factors $\frac{\alpha}{(p+1)!}$ (which appear in Eq. (25) at $d = 1, m = p + 1$).
- **Formalization & counterexample**: `unifiedBeta_one_eq_sum_prod` and `unifiedErrorCoeff_one_leading` (`Papers/arxiv_2105_12997/GeneratorTables.lean`) prove the $(\lambda - l)$ product formula and $\frac{\alpha}{(p+1)!}$ prefactor. Discrepancy witnesses `printed_explicitBeta_two_zero_ne_unifiedBeta`, `printed_errorCont_two_zero_ne_unifiedErrorCoeff` (`GeneratorTables.lean`), and `erratum_prop2_eq11_and_eq12` (`FiniteDifferences.lean`) verify the divergence at $p = 2, 3$ and $\lambda = 0$.

### 4. Quadratic Coefficient in Table 1 and Missing $z^2$ in Eq. (10)

- **Compiled source statement**:
  - In Table 1, the $p = 2$ Lubich polynomial is printed as $\frac{3}{2} - 2z + \frac{3}{2} z^2$ instead of $\frac{3}{2} - 2z + \frac{1}{2} z^2$ (note that $\frac{3}{2} - 2z + \frac{3}{2}z^2$ does not vanish at $z = 1$, whereas Table 2 at $p = 2, \lambda = 0$ gives $\beta_2 = \frac{1}{2}$).
  - In Eq. (10), the quadratic term is printed as $(\frac{1}{2} - \frac{r}{\alpha})$ with the factor $z^2$ omitted.
- **Formalization & counterexample**: `lubichPoly_two` and `unifiedPoly_nasir_nafa_two` (`Papers/arxiv_2105_12997/GeneratorTables.lean`) formalize $\frac{3}{2} - 2z + \frac{1}{2}z^2$ and $(\frac{3}{2} - \frac{r}{\alpha}) + (-2 + \frac{2r}{\alpha})z + (\frac{1}{2} - \frac{r}{\alpha})z^2$. Discrepancy witnesses `printed_lubich_two_ne_lubichPoly`, `printed_nasir_nafa_two_ne_unifiedPoly` (`GeneratorTables.lean`), and `erratum_table1_p2_and_sec53_remainder` (`FiniteDifferences.lean`) exhibit the differences explicitly.

### 5. Upper Endpoint $m = N + p$ in Theorem 2, Eq. (25)

- **Compiled source statement**: Eq. (25) states $R_m = \frac{\alpha}{m!\,d} \sum_{j=0}^{N-1} (\lambda - j)^m \beta_j$ for $m = N, N+1, \dots, N + p$, whereas the proof of Theorem 2 restricts $m$ to $N \le m < N + p$. At $m = N + p = 2p + d$, the expansion $(1 + X)^{\alpha/d} = 1 + \frac{\alpha}{d} X + \frac{(\alpha/d)(\alpha/d - 1)}{2!} X^2 + \cdots$ receives an additional quadratic contribution $\frac{(\alpha/d)(\alpha/d - 1)}{2} b_N^2$ from $X^2 = (b_N z^p + \cdots)^2$.
- **Formalization & counterexample**: `unified_generator_asymptotic_error_expansion` (`Papers/arxiv_2105_12997/UnifiedFormulas.lean`) proves $a_l = R_{l+d}$ for $p \le l < 2p$ (i.e. $N \le l + d < N + p$). In `Papers/arxiv_2105_12997/FiniteDifferences.lean`, `erratum_thm2_endpoint_m_eq_N_add_p` verifies for $d = 1, p = 1, \alpha = 2, r = 0$ ($N = 2, m = 3$) that $[z^2] G(z) = \frac{7}{12}$ whereas the linear formula $R_3$ evaluates to $\frac{1}{3} \ne \frac{7}{12}$.

### 6. Divisor in the J. C. P. Miller Recurrence (Section 5.1, Eq. (27))

- **Compiled source statement**: Eq. (27) prints $w_m = \frac{1}{m w_0} \sum_{k=1}^M (k(\gamma + 1) - m) \beta_k w_{m-k}$ with $w_0 = \beta_0^\gamma$ in the denominator instead of $\beta_0$. Differentiating $W(z) = P(z)^\gamma$ gives $P(z) W'(z) = \gamma P'(z) W(z)$, whose $[z^{m-1}]$ coefficient yields $m \beta_0 w_m = \sum_{k=1}^M (k(\gamma + 1) - m) \beta_k w_{m-k}$ (as evaluated in Section 5.4, where $w_1 = -\frac{161}{96}$).
- **Formalization & counterexample**: `millerWeight` and `constantCoeff_and_mul_derivative_eq_iff_coeff_eq_millerWeight` (`Papers/arxiv_2105_12997/MillerSeries.lean`) formalize the $\frac{1}{m \beta_0}$ recurrence. In `Papers/arxiv_2105_12997/FiniteDifferences.lean`, `erratum_miller_eq21_divisor` verifies on the Section 5.4 parameters ($d = 1, \gamma = 2, p = 3, r = 1$) that dividing by $1 \cdot w_0$ gives $-\frac{7}{4}$ whereas the true weight is $w_1 = -\frac{161}{96}$.

### 7. Truncation Remainder Derivative Order in Sections 5.3–5.4

- **Compiled source statement**: In Sections 5.3 and 5.4, the truncation error for an $\alpha$-th derivative formula of approximation order $p$ is written as $R_p h^p f^{(p)}(\xi)$ (e.g., $-\frac{7}{120} h^4 f^{(4)}(\xi)$ for a third derivative at order $p = 4$) rather than $R_p h^p f^{(\alpha + p)}(\xi)$ (matching Proposition 1, Eq. (12) at integer $\alpha$).
- **Formalization & counterexample**: `isBigO_compactFiniteDiff_sub`, `compactFiniteDiff_monomial_sub_iteratedDeriv`, and `isBigO_nonCompactFiniteDiff_sub` (`Papers/arxiv_2105_12997/FiniteDifferences.lean`) formalize the $h^p f^{(\alpha + p)}$ truncation expansion. In `FiniteDifferences.lean`, `erratum_table1_p2_and_sec53_remainder` evaluates the central $d = \alpha = 3, p = 4, r = 3$ operator on $f(x) = x^4$: the scheme is exact (`0 = 0`), whereas $-\frac{7}{120} h^4 f^{(4)}(\xi) = -\frac{7}{5} h^4 \ne 0$.

### 8. Gamma Argument Typo in Section 6.2, Example 2 (Eq. (34))

- **Compiled source statement**: Eq. (34) states the fractional boundary value problem as $D^\alpha y(x) = \frac{\Gamma(4 + x)}{6} x^3$ for exact solution $y(x) = x^{3+\alpha}$, printing $\Gamma(4 + x)$ in place of $\Gamma(4 + \alpha)$.
- **Formalization & counterexample**: `example2ExactSol_fractional_deriv` (`Papers/arxiv_2105_12997/UnifiedFormulas.lean`) proves ${}^{RL}D_{0+}^\alpha(t^{3+\alpha})(x) = \frac{\Gamma(4+\alpha)}{6} x^3$ for $1 < \alpha < 2$ and $x > 0$, and `erratum_example2_gamma_arg` verifies at $x = 1/2, \alpha = 3/2$ that $\frac{\Gamma(4+x)}{6} x^3 = \frac{\Gamma(9/2)}{48} \ne \frac{\Gamma(11/2)}{48} = {}^{RL}D_{0+}^{3/2}(t^{9/2})(1/2)$.

### 9. Regularity $C^{m+n+2} \cap W^{m+n+2,1}$ in Proposition 1 and Theorems 1–2

- **Compiled source statement**: Proposition 1 (Section 2, Eq. (12)) states $f \in C^{m+n+1}(\mathbb{R})$ and $D^k f \in L^1(\mathbb{R})$ for $0 \le k \le m+n+1$ ($n = \lfloor \alpha \rfloor + 1$), and Theorem 1 (Section 3) assumes the hypotheses of Proposition 1. However, $f \in C^{m+n+1} \cap W^{m+n+1,1}$ only yields $|\hat{f}(\xi)| \le C (1 + |\xi|)^{-(m+n+1)}$ via integration by parts, for which the Fourier-inversion majorant $(1 + |\xi|)^{\alpha + m + 1 - (m + n + 1)} = (1 + |\xi|)^{\alpha - (\lfloor \alpha \rfloor + 1)}$ has exponent in $[-1, 0)$ and is not $L^1$-integrable on $\mathbb{R}$.
- **Formalization & witness**: `gtaDiffLeft_asymptotic_expansion`, `gtaDiffRight_asymptotic_expansion`, `approximatesLeftOrderAt_of_symbol_bound`, `approximatesRightOrderAt_of_symbol_bound` (`FractionalApprox.lean`), and `unified_generator_order_iff_vandermonde_system`, `unified_generator_asymptotic_error_expansion`, `w22_millerWeight_summable_and_order_two` (`UnifiedFormulas.lean`) assume one additional derivative, $f \in C^{m+n+2}(\mathbb{R}) \cap W^{m+n+2,1}(\mathbb{R})$ (at $m = p - 1$ for order-$p$ accuracy, this is $p + n + 1$), so that integration by parts yields $|\hat{f}(\xi)| \le C (1 + |\xi|)^{-(m+n+2)}$ and ensures $L^1$ integrability of $|\xi|^{\alpha+m+1} \hat{f}(\xi)$ for Fourier inversion of the $O(h^{m+1})$ remainder. In `FiniteDifferences.lean`, `erratum_prop1_regularity_l1_exponent` proves for every $\alpha > 0$ and $m \in \mathbb{N}$ that $(1 + |\omega|)^{\alpha + m + 1 - (m + n + 1)}$ is not integrable on $\mathbb{R}$, whereas $(1 + |\omega|)^{\alpha + m + 1 - (m + n + 2)}$ is integrable. By contrast, the classical integer-order finite-difference theorems `isBigO_compactFiniteDiff_sub` and `isBigO_nonCompactFiniteDiff_sub` (`FiniteDifferences.lean`) use local Taylor expansion and require only $C^{\alpha+p+1}(\mathbb{R})$.

### 10. Positivity / Root-Stability Guard in Theorem 1 (Eq. (17))

- **Compiled source statement**: Theorem 1 (Section 3, Eq. (17)) characterizes order-$p$ approximation for $W(z) = P(z)^{\alpha/d}$ without an explicit positivity or root-stability guard on $P(z)$.
- **Formalization & counterexample**: When $\alpha / d$ is an even integer, the negated polynomial $-P(z)$ yields the same $W(z) = (-P(z))^{\alpha/d}$ while negating the Vandermonde right-hand side to $-d!\,\delta_{d,k}$, as isolated in `MillerSeries.eventually_pos_and_isBigO_iff_taylorMoment_eq_ite` (requiring $P(\mathrm{e}^{-z}) > 0$ near $0^+$) and witnessed concretely by `erratum_thm1_even_power_negation` (`FiniteDifferences.lean`, at $d = 1, p = 1, \alpha = 2, r = 0$). In `UnifiedFormulas.lean`, `unified_generator_order_iff_vandermonde_system` requires no pre-factorization of $P(z)$, assuming only $P(0) > 0$ and nonvanishing of $P(z)$ on the open unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$ (which guarantees $P(\mathrm{e}^{-z}) > 0$ on $(0, \infty)$, summability of the J. C. P. Miller weights, and—once the Vandermonde system gives $P(z) = (1-z)^d R(z)$ with $R(1) = 1$—the global imaginary-axis symbol bound via `exists_symbol_bound_of_open_disk`); similarly, `unified_generator_asymptotic_error_expansion` assumes only $R(0) > 0$ and open-unit-disk nonvanishing of $R = \text{unifiedAuxPoly } d\;p\;(rd/\alpha)$ (while Section 6.2 proves closed-disk `IsUnitDiskRootStable` for $W_{2,2}(z)$ when $\alpha > 4r/3$). The unfactored symbol-level equivalence without disk hypotheses is separately proved in `MillerSeries.eventually_pos_and_isBigO_iff_taylorMoment_eq_ite` and `UnifiedFormulas.taylorMoment_eq_ite_iff_vandermonde_system`.

### 11. Algorithm 2 Operation Count Benchmark ($969$ vs. $968$) in Section 4.3

- **Compiled source statement**: Section 4.3 states that Algorithm 2 computes the numerators for $d = 10, p = 10$ ($N = 20$) in $968$ additions and multiplications.
- **Formalization & note**: In `Papers/arxiv_2105_12997/VandermondeEsp.lean`, `algNumeratorOpCount d p` counts every loop-body recurrence step across Stage 1 ($\sum_{m=1}^{N-1}(m + 1) = (N - 1)(N + 2)/2$) and Stage 2 ($2(N - 1)N$), giving `algNumeratorOpCount 10 10 = 209 + 760 = 969` (`algNumeratorOpCount_ten_ten_lt_direct`), one above $968$ (corresponding to omitting one trivial boundary initialization update such as $m = 1, k = 1$ with $p_1 = 0$).
