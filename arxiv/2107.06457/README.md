# Formalization of `arXiv:2107.06457`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Dirichlet Series Under Standard Convolutions: Variations on Ramanujan's
Identity for Odd Zeta Values* (`arXiv:2107.06457`; *The Ramanujan Journal*, 2022).

## Formalization Notes

All notes below refer to the compiled LaTeX in `main.tex` for
Parth Chavan, Sarth Chavan, Christophe Vignat, and Tanay Wakhare, *Dirichlet Series Under
Standard Convolutions: Variations on Ramanujan's Identity for Odd Zeta Values* (`arXiv:2107.06457`,
*The Ramanujan Journal*, 2022, DOI `10.1007/s11139-022-00624-x`).

Every statement discrepancy listed in Section 1 is refuted on genuine mathematical domains
(without relying on Lean's totalized division-by-zero, pole, or divergent-series conventions) by
formal counterexamples in [`Errata.lean`](Papers/arxiv_2107_06457/Errata.lean) (Sections 1–3.1.2) and
[`ErrataSpecialCases.lean`](Papers/arxiv_2107_06457/ErrataSpecialCases.lean) (Sections 3.1.3–3.5), and its repaired
counterpart is proved under standard Lean axioms in the companion modules. Minor typographical
misprints are summarized in Section 2.

---

### 1. Statement Discrepancies (with Formal Counterexamples & Repairs)

### 1.1 Berndt–Straub `coth` identity (`main.tex:207–213`)

- **Source statement**: `main.tex:210–213` writes the hyperbolic cotangent form of Ramanujan's
  identity (`eq:Ramanujan_main`) for positive integers $n$ and $\alpha, \beta > 0$ with
  $\alpha\beta = \pi^2$ with right-hand side prefactor $-2^{2n}$.
- **Note**: Because $\coth(u) = 1 + \frac{2}{e^{2u}-1}$ doubles the exponential series (while
  the constant $1$ contributes $\zeta(2n+1)$ cancelling the $\frac{1}{2}\zeta(2n+1)$ terms), the
  true right-hand side prefactor is $+2^{2n+1}$, not $-2^{2n}$. At $n = 1, \alpha = \beta = \pi$,
  the left-hand side equals $7\pi^2/90 > 0$, whereas the printed right-hand side evaluates to
  $-7\pi^2/180 < 0$.
- **Counterexample and formalization**: Disproved at $n = 1, \alpha = \beta = \pi$ in
  `ramanujan_coth_identity_erratum` ([`Errata.lean`](Papers/arxiv_2107_06457/Errata.lean)); repaired with prefactor
  $+2^{2n+1}$ in `ramanujan_coth_identity` ([`RamanujanIdentities.lean`](Papers/arxiv_2107_06457/RamanujanIdentities.lean)).

### 1.2 Lerch's identity (`eq1.1`, `main.tex:223–227`)

- **Source statement**: `main.tex:223–227` writes equation `(1.2)` (`eq1.1`) for all
  $n \ge 0$ by substituting $\alpha = \beta = \pi$ into Ramanujan's formula `eq:Ramanujan_main`.
- **Note**:
  1. At $n = 0$, the left-hand side is $\zeta(1)$, which has a simple pole (the harmonic series
     diverges and $\zeta(s)$ has no finite limit as $s \to 1$), whereas the exponential series on
     the right-hand side converges.
  2. For even $n \ge 2$, $\alpha^{-n} - (-\beta)^{-n} = \pi^{-n} - (-\pi)^{-n} = 0$ cancels
     Ramanujan's left-hand side, so dividing by $\pi^{-n}$ in `eq1.1` is invalid: at $n = 2$,
     $\mathrm{Re}\,\zeta(5) > 1$, whereas the finite Bernoulli sum vanishes identically and the
     exponential series is nonnegative, making the right-hand side $\le 0$.
- **Counterexample and formalization**: Disproved at $n = 0$ in `lerch_eq1_pole_at_zero` and at $n = 2$
  in `lerch_eq1_even_counterexample` ([`Errata.lean`](Papers/arxiv_2107_06457/Errata.lean)); repaired for odd integers
  $n \in \mathbb{N}$ in `lerch_odd_zeta` ([`RamanujanIdentities.lean`](Papers/arxiv_2107_06457/RamanujanIdentities.lean)).

### 1.3 Dedekind eta logarithm sign (`main.tex:240–241`)

- **Source statement**: `main.tex:241` states that at $n = -1$ (for $\alpha, \beta > 0$ with
  $\alpha\beta = \pi^2$),
  $$\sum_{m=1}^\infty \frac{1}{m(e^{2\alpha m} - 1)} - \sum_{m=1}^\infty \frac{1}{m(e^{2\beta m} - 1)} = \frac{\beta - \alpha}{12} - \frac{1}{4}\log\left(\frac{\alpha}{\beta}\right).$$
- **Note**: Taking the logarithm of the modular invariance identity
  $\alpha^{1/4} e^{-\alpha/12} \prod_{m=1}^\infty (1 - e^{-2\alpha m}) = \beta^{1/4} e^{-\beta/12} \prod_{m=1}^\infty (1 - e^{-2\beta m})$
  yields $+\frac{1}{4}\log(\alpha/\beta)$, not $-\frac{1}{4}\log(\alpha/\beta)$. For
  $\alpha = 1, \beta = \pi^2$, $\log(\alpha/\beta) < 0$ produces a nonzero discrepancy.
- **Counterexample and formalization**: Disproved in `eta_log_sign_erratum` ([`Errata.lean`](Papers/arxiv_2107_06457/Errata.lean));
  repaired in `ramanujan_eta_log_identity` ([`RamanujanIdentities.lean`](Papers/arxiv_2107_06457/RamanujanIdentities.lean)).

### 1.4 Divisor-series `2n - 1` exponent (`main.tex:248`)

- **Source statement**: `main.tex:248` rewrites Ramanujan's series (with $q = e^{-2\alpha}$) as
  $$\sum_{m=1}^\infty \frac{1}{m^{2n+1}(e^{2\alpha m} - 1)} = \sum_{m=1}^\infty \frac{e^{-2\alpha m}}{m^{2n+1}(1 - e^{-2\alpha m})} = \sum_{m=1}^\infty \frac{q^m}{m^{2n-1}(1 - q^m)} = \sum_{m=1}^\infty q^m \sum_{d \mid m} \frac{1}{d^{2n-1}}.$$
- **Note**: The third and fourth expressions print $2n - 1$ instead of $2n + 1$. At
  $n = 1, \alpha = 1$, the true left-hand side sums $m^{-3}(e^{2m} - 1)^{-1}$, which is strictly
  smaller in real part than both printed $2n - 1 = 1$ expressions.
- **Counterexample and formalization**: Disproved at $n = 1, \alpha = 1$ in
  `ramanujan_series_inv_pow_erratum` ([`Errata.lean`](Papers/arxiv_2107_06457/Errata.lean)); repaired with exponent
  $2n + 1$ in `ramanujan_series_inv_pow_eq_tsum_sigma`
  ([`RamanujanIdentities.lean`](Papers/arxiv_2107_06457/RamanujanIdentities.lean)).

### 1.5 Proposition 2.1 (`Ramanujan_zeta`, `main.tex:290–297`)

- **Source statement**: `main.tex:290–297` states Proposition 2.1 for any non-negative integer
  $n \ge 0$ with right-hand side
  $$\frac{(-1)^n}{\pi^{2n+2}} \sum_{k=1}^n \zeta(2n)\,\zeta(2n - 2k + 2)\,\alpha^{n-k+1}\beta^k.$$
- **Note**:
  1. At $n = 0$, $\zeta(2n + 1) = \zeta(1)$ hits the simple pole of the Riemann zeta function.
     Moreover, even if any finite complex replacement $c \in \mathbb{C}$ is substituted for
     $\zeta(1)$ so that the two $\frac{1}{2}c$ terms cancel ($\alpha^0 = (-\beta)^0 = 1$), the
     remaining finite terms $-\left(\frac{1}{2\alpha} - \frac{1}{2\beta}\right)\zeta(2) = \frac{\alpha - \beta}{12}$
     cancel $\frac{\beta - \alpha}{12}$ from the Dedekind eta logarithm identity
     (`ramanujan_eta_log_identity`), leaving $\frac{1}{4}\log(\alpha/\beta) \ne 0$ whenever
     $\alpha \ne \beta$ (e.g., $\alpha = 1, \beta = \pi^2$), which disagrees with the empty sum
     $0$ on the right-hand side. Thus $n \ge 1$ is genuinely necessary.
  2. For $n \ge 1$, the summand omits the alternating sign $(-1)^k$ inside the sum: at
     $n = 1, \alpha = \beta = \pi$, the true right-hand side is $+\pi^2/36 > 0$ whereas the printed
     formula gives $-\pi^2/36 < 0$.
  3. Inside the summand, the first zeta factor is printed as $\zeta(2n)$ rather than $\zeta(2k)$,
     which fails for $n \ge 2$ even if $(-1)^k$ is restored (since $\zeta(2) \ne \zeta(4)$).
- **Counterexample and formalization**: Disproved at $n = 0$ in `ramanujan_zeta_prop_zero_erratum`, at
  $n = 1$ in `ramanujan_zeta_prop_erratum_one`, and at $n = 2$ in
  `ramanujan_zeta_prop_erratum_two` ([`Errata.lean`](Papers/arxiv_2107_06457/Errata.lean)); repaired for $1 \le n$ in
  `ramanujan_zeta_convolution` ([`RamanujanIdentities.lean`](Papers/arxiv_2107_06457/RamanujanIdentities.lean)).

### 1.6 Theorem 3.1 $\mu$-ratio identity (`main.tex:511–517, 1137–1144`)

- **Source statement**: Rewriting `eq:Ramanujan extended` in terms of $\mu = \beta/\alpha$,
  `main.tex:513, 1142` writes the $\zeta(2N+2)$ term on the right-hand side as
  $-\frac{\mu^{N+1} + (-1)^{N+1}}{2}\,\zeta(2N+2)$.
- **Note**: Setting $\alpha = 1, \beta = \mu$ and negating `eq:Ramanujan extended` yields
  $-\frac{1 + (-\mu)^{N+1}}{2}\,\zeta(2N+2)$, not $-\frac{\mu^{N+1} + (-1)^{N+1}}{2}\,\zeta(2N+2)$.
  Whenever $N$ is even and $\mu \ne 1$, the two factors differ: at $N = 2, \mu = 2$,
  $-\frac{1 + (-2)^3}{2} = +\frac{7}{2}$ whereas $-\frac{2^3 + (-1)^3}{2} = -\frac{7}{2}$, giving a
  mismatch of $7\zeta(6) \ne 0$.
- **Counterexample and formalization**: Disproved at $N = 2, \mu = 2$ in
  `generalized_ramanujan_ratio_erratum` ([`Errata.lean`](Papers/arxiv_2107_06457/Errata.lean)); repaired in
  `generalized_ramanujan_ratio` ([`RamanujanIdentities.lean`](Papers/arxiv_2107_06457/RamanujanIdentities.lean)).

### 1.7 Theorem 3.2 (`thm:Bernoulli n terms`, `eq:Bernoulli 2 terms`), $\psi_x(z)$, and Oberhettinger `(1.53)` (`main.tex:527–554, 1148–1200`)

- **Source statement**: `main.tex:527–542, 1154` assumes $0 \le y_i \le 1$ throughout (including
  $N = 1$, $\psi_x(z)$, and Oberhettinger's `(1.53)`), and sums Theorem 3.2 over
  $\{(k_1, \dots, k_n) : 0 \le k_i \le N + 1, \sum_{i=1}^n k_i = N + 1\}$.
- **Note**:
  1. **Index constraint in Theorem 3.2**: Copying $\sum_{i=1}^n k_i = N + 1$ from the $n = 2$ case
     (`eq:Bernoulli 2 terms`) omits the $(n - 2)$-shift from the $n$-fold product of $\omega_i^{-1}$
     weights: the true constraint is $\sum_{i=1}^n k_i = N + n - 1$ (with $0 \le k_i \le N + n - 1$).
     For $n = 3, N = 2$, $\omega = (1, i, 1 + i)$, and $y = (1/2, 1/2, 1/2)$, every tuple with
     $k_1 + k_2 + k_3 = 3$ contains an odd $k_i$ where $B_{k_i}(1/2) = 0$, making the printed
     left-hand side $0$, while the true right-hand side equals $(1 + i)/480 \ne 0$.
  2. **Boundary $y_i \in \{0, 1\}$ failures for `(1.53)`, $\psi_x(z)$, and $N = 1$**: Whereas
     Oberhettinger's cosine expansion `(1.51)` and the $N \ge 2$ Bernoulli convolutions hold on all
     of $[0, 1]$, at the endpoints $y_i \in \{0, 1\}$:
     - Oberhettinger's sine series `(1.53)` vanishes identically on the left-hand side, whereas its
       right-hand side evaluates to $\pm \frac{\omega^2}{8\pi} \ne 0$ (as noted in Oberhettinger,
       `(1.53)` requires $0 < y < 1$);
     - the unordered series for $\psi_x(z)$ is not `Summable`, and its symmetric partial sums
       converge to $1 - \frac{\omega z}{2}\coth(\omega z/2)$, differing from
       $1 - \omega z \frac{e^{\omega z y}}{e^{\omega z}-1}$ by $-\frac{\omega z}{2}$ at $y = 0$
       (and $+\frac{\omega z}{2}$ at $y = 1$);
     - at $N = 1$ in both `eq:Bernoulli 2 terms` and Theorem 3.2, the unordered series fails to be
       `Summable`, and for $n = 2, \omega = (1, i), y = (0, 0)$ the combined symmetric partial sums
       vanish identically for every truncation $M \in \mathbb{N}$, contradicting the nonzero
       left-hand sides $1/4$ and $i/4$.
- **Counterexample and formalization**: Disproved in `bernoulli_n_terms_index_erratum`,
  `oberhettinger_sin_zero_erratum`, `psi_bernoulli_zero_erratum`, and
  `bernoulli_n_terms_one_zero_erratum` ([`Errata.lean`](Papers/arxiv_2107_06457/Errata.lean)); repaired in
  `tendsto_oberhettinger_sin`, `psi_bernoulli_genfun`
  ([`BernoulliFourier.lean`](Papers/arxiv_2107_06457/BernoulliFourier.lean)), `bernoulli_n_fold_conv` and
  `bernoulli_two_fold_conv` ($N \ge 2$ on $[0, 1]$), and `bernoulli_n_fold_conv_one_tsum`,
  `bernoulli_n_fold_conv_one`, `bernoulli_two_fold_conv_one` ($N = 1$ on $(0, 1)$) in
  [`BernoulliEuler.lean`](Papers/arxiv_2107_06457/BernoulliEuler.lean).

### 1.8 Corollary 3.3 (`cor:Euler`, `main.tex:560–571`)

- **Source statement**: `main.tex:560–571` writes prefactor $\frac{2^{2N + n + 3}}{\omega_1 \cdots \omega_n}$
  and the left-hand index sum $\sum_{i=1}^n k_i = N + 1$.
- **Note**:
  1. Integrating $\prod_{i=1}^n \frac{B_{k_i}(y_i)}{k_i!}$ over $[x_i, x_i + 1/2]^n$ using
     $\int_x^{x+1/2} B_k(y)\,\mathrm{d}y = \frac{E_k(2x)}{2^{k+1}}$ on the index hyperplane
     $\sum_{i=1}^n k_i = N + n - 1$ introduces a factor $2^{\sum (k_i + 1)} = 2^{N + 2n - 1}$,
     and the single remaining oscillatory integral $\int_x^{x+1/2} e^{2\pi i m y}\,\mathrm{d}y$
     for odd $m$ contributes one additional factor of $2$, yielding overall prefactor
     $2^{N + 2n}$ rather than $2^{2N + n + 3}$. At $n = 2, N = 1$ (where $N + 1 = N + n - 1 = 2$
     isolates the power of $2$), $2^{2N+n+3} = 128$ exceeds the true $2^{N+2n} = 32$ by a factor
     of $4$.
  2. The left-hand side inherits the incorrect constraint $\sum_{i=1}^n k_i = N + 1$ from
     Theorem 3.2: at $n = 3, N = 2$, $\omega = (1, i, 1 + i)$, $x = (1/4, 1/4, 1/4)$, the printed
     left-hand side vanishes by $E_{\mathrm{odd}}(1/2) = 0$ while the right-hand side is nonzero.
- **Counterexample and formalization**: Disproved independently in `euler_cor_pow_erratum` and
  `euler_cor_index_erratum` ([`Errata.lean`](Papers/arxiv_2107_06457/Errata.lean)); repaired in `euler_n_fold_conv`
  ([`BernoulliEuler.lean`](Papers/arxiv_2107_06457/BernoulliEuler.lean)).

### 1.9 Corollary 3.6 (`cor:shifted zeta`, `main.tex:730–740`)

- **Source statement**: `main.tex:730–740` states Corollary 3.6 "For arbitrary positive integers
  $c$ and $d$, and arbitrary negative real numbers $\alpha$ and $\beta$".
- **Note**: For positive integers $c, d \ge 1$ (even when avoiding all $\zeta(1)$ poles on
  the left-hand side, e.g., $c = d = 2$ and $N = 1$ where $\zeta(2)\zeta(0) = -\pi^2/12$), the
  divisor function satisfies $\tau_c(n) \ge n^c$, so the double series on the right-hand side
  diverges: for $c = d = 2$, $N = 1$, $\alpha = \beta = -1$, the $n = m$ diagonal term in the
  inner sum over $n$ already exceeds $1/2$ for every $m \ge 1$, so the outer sum over $m$ fails
  to tend to $0$. Moreover, only $\alpha^2$ and $\beta^2$ appear in the formula, so restricting
  $\alpha, \beta$ to negative reals is unnecessary (while $\alpha, \beta \ne 0$ suffices once
  $c, d \le 0$).
- **Counterexample and formalization**: Disproved at $c = d = 2, N = 1, \alpha = \beta = -1$ in
  `shifted_zeta_positive_cd_erratum` ([`ErrataSpecialCases.lean`](Papers/arxiv_2107_06457/ErrataSpecialCases.lean));
  repaired for integers $c, d \le 0$ and nonzero $\alpha, \beta \in \mathbb{R}$ in
  `shifted_zeta_divisor_convolution` ([`DivisorZeta.lean`](Papers/arxiv_2107_06457/DivisorZeta.lean)).

### 1.10 Bessel zeta $\nu = 3/2$ Corollary 3.9 (`main.tex:818–833`)

- **Source statement**: `main.tex:818–833` writes
  $$\sum_{k=1}^N (-1)^{k-1}\alpha^{N-k+1}\beta^k \zeta_{B, 3/2}(k)\zeta_{B, 3/2}(N+1-k)$$
  equal to $-\frac{3}{2}\zeta_{B,3/2}(N+1)[\alpha^{N+1} + (-\beta)^{N+1}] + \alpha^N\beta \sum_{n=1}^\infty \frac{1}{z_n^{2N}} (\cdots) + (-1)^{N+1}\beta^N\alpha \sum_{n=1}^\infty \frac{1}{z_n^{2N+1}} (\cdots)$.
- **Note**: Three discrepancies occur relative to Theorem 3.7 (`thm:The-Bessel-zeta`) at
  $\nu = 3/2$:
  1. Changing $(-1)^k$ on the left-hand side to $(-1)^{k-1}$ negates the left-hand side relative
     to Theorem 3.7 (`\sum (-1)^k ... = \frac{3}{2}(...) - \frac{\dots}{2} - \frac{\dots}{2}`),
     while the first right-hand term $-\frac{3}{2}$ matches the negated equation yet the two
     infinite series carry positive signs (`+1` and `+(-1)^{N+1}`) rather than matching Theorem 3.7
     with `-1/2` (and flipped to `+1/2` after multiplying the whole equation by `-1`).
  2. Both infinite series on the right-hand side omit the overall factor of $1/2$ inherited from
     Theorem 3.7.
  3. The second infinite series prints $z_n^{2N+1}$ in the denominator instead of $z_n^{2N}$ (one
     factor of $z_n$ is absorbed from $I_{1/2}(r z_n)/I_{3/2}(r z_n) = r z_n / (r z_n \coth(r z_n) - 1)$
     in both series identically).
- **Counterexample and formalization**: Disproved at $N = 1, \alpha = \beta = 1$ in
  `bessel_three_halves_erratum` ([`ErrataSpecialCases.lean`](Papers/arxiv_2107_06457/ErrataSpecialCases.lean)); repaired in
  `bessel_zeta_three_halves` ([`BesselZeta.lean`](Papers/arxiv_2107_06457/BesselZeta.lean)).

### 1.11 Bessel zeta $\nu = -1/2$ Corollary 3.10 (`main.tex:835–857`)

- **Source statement**: `main.tex:835–857` substitutes $\nu = -1/2$, $j_{-1/2,n} = \frac{\pi}{2}(2n-1)$,
  and $I_{-3/2}(z)/I_{-1/2}(z) = \tanh z - 1/z$ into Theorem 3.7, retaining explicit
  $\zeta(2N+2)$ terms and factors $\alpha^{N+1}/2$ and $(-\beta)^{N+1}/2$ before the $\tanh$
  series.
- **Note**: Using $\sum_{q=1}^\infty (2q-1)^{-(2N+2)} = (1 - 2^{-(2N+2)})\zeta(2N+2)$,
  the $-1/z$ part of $\tanh z - 1/z$ cancels the $-\frac{1}{2}(\alpha^{N+1} + (-\beta)^{N+1})(2^{2N+2}-1)\zeta(2N+2)$
  constant term from Theorem 3.7 *identically*. The printed equation omits this cancellation, adds
  an extra spurious $+2^{2N}(\alpha^{N+1}(-\beta)^{N+1})\frac{2^{2N+2}-1}{\pi^{2N+2}}\zeta(2N+2)$
  term, and retains a doubled `/ 2` factor in front of both $\tanh$ series (after clearing
  $\pi^{-(2N+2)}$ and substituting $\frac{\pi}{2}(2q-1)$ into $j_{-1/2,q}^{2N+1}$, the factor
  $\frac{1}{2} \cdot 2^{2N+1} = 2^{2N}$ leaves no extra `/ 2`).
- **Counterexample and formalization**: Disproved at $N = 1, \alpha = \beta = 1$ in
  `bessel_neg_one_half_erratum` ([`ErrataSpecialCases.lean`](Papers/arxiv_2107_06457/ErrataSpecialCases.lean)); repaired in
  `bessel_zeta_neg_one_half` ([`BesselZeta.lean`](Papers/arxiv_2107_06457/BesselZeta.lean)).

### 1.12 Multisection Theorem 3.12 (`Dixit_thm`) and Remark 3.13 (`rem3.13`, `eq:Atul`, `main.tex:916–952`)

- **Theorem 3.12 (`Dixit_thm`, `main.tex:916–936`)**:
  - **Note**:
    1. For odd $m \ge 3$, converting $\cot(\pi z e^{i j \pi / m})$ with
       $z = (n^2\beta/\alpha)^{1/(2m)} e^{i\pi/(2m)}$ into $\coth$ via $\cot(i w) = -i \coth(w)$ and
       $(e^{i\pi/(2m)})^m = i$ requires multiplying the first series by $(-1)^{(m+1)/2}$, which is
       omitted in `eq:multisection identity`.
    2. `main.tex:918, 921` states `eq:multisection` and `Dixit_thm` for any positive odd integer
       $m$ ($m \ge 1$), whereas both fail at $m = 1$: in `eq:multisection`, the cotangent
       Mittag-Leffler identity $\sum_{p=1}^\infty \frac{2z^2}{z^2 - p^2} = -1 + \pi z \cot(\pi z)$
       contributes a constant $-1/2$ that cancels only when $m \ge 3$ (via
       $\sum_{j=-(m-1)/2}^{(m-1)/2} (-1)^j e^{-i j\pi/m} = 0$), whereas at $m = 1$ the single
       $j = 0$ term equals $1$, leaving `eq:multisection` off by $-1/2$ (at $z = 1/2$, the
       left-hand side is strictly negative while the right-hand side vanishes). Consequently, at
       $m = 1$, `Dixit_thm` fails under both the printed $+1$ sign and the $(-1)^{(m+1)/2} = -1$
       sign (missing $\frac{\alpha^{N+1}}{2}\zeta(2N+2)$ relative to Theorem 3.1; note that the
       series $\sum_{n \ge 1} 1/n^{2m} = \zeta(2)$ still converges at $m = 1$, so the obstruction is
       purely the non-vanishing constant term in `eq:multisection`).
  - **Counterexample and formalization**: Disproved at $m = 5, N = 1, \alpha = \beta = 1$ (sign discrepancy) in
    `multisection_thm_erratum` and at $m = 1$ (both `eq:multisection` at $z = 1/2$ and `Dixit_thm`
    under both signs) in `multisection_m_one_erratum`
    ([`ErrataSpecialCases.lean`](Papers/arxiv_2107_06457/ErrataSpecialCases.lean)); repaired for odd $m \ge 3$ in
    `multisection_cot_identity`, `multisection_coth_identity`, and `dixit_multisection_convolution`
    ([`Multisection.lean`](Papers/arxiv_2107_06457/Multisection.lean)).
- **Remark 3.13 (`rem3.13`, `eq:Atul`, `main.tex:937–952`)**:
  - **Note**: Three errors occur in the stated specialization of Dixit and Maji (`eq:Atul`):
    1. The parameter condition is written as $\alpha\beta^N = \pi^{N+1}$, whereas the parameter
       transformation $\tilde{\alpha} = 2^{2(m-1)}\alpha^{2m/(m+1)}$, $\tilde{\beta} = \beta^{2m/(m+1)}$
       satisfying $\tilde{\alpha}^{1/m}\tilde{\beta} = 4^{(m-1)/m}\pi^2$ (matching `eq:Atul`)
       requires $\alpha\beta^m = \pi^{m+1}$ (independent of $N$). Choosing $m = 3, N = 1, \alpha = 1, \beta = \pi^2$
       satisfies $\alpha\beta^N = \pi^{N+1}$ while failing `eq:Atul` under both signs of the
       Bernoulli sum.
    2. The finite Bernoulli sum on the right-hand side carries $+(-1)^{N + (m+1)/2}$ instead of
       $-(-1)^{N + (m+1)/2}$ (matching Dixit–Maji, and also matching the sign after propagating
       the corrected $(-1)^{(m+1)/2}$ from Theorem 3.12).
    3. For odd $m \ge 3$, $\lfloor N + (m+1)/(2m)\rfloor = N$, whereas at $m = 1$ the upper limit
       equals $\lfloor N + 1\rfloor = N + 1$ and `eq:Atul` fails across all interpretations of the
       summation range (`Icc 0 (N+1)` with $\mathbb{Z}$- or $\mathbb{N}$-indexed Bernoulli factors,
       as well as `Icc 0 N`).
  - **Counterexample and formalization**: Disproved at $m = 3, N = 1, \alpha = \beta = \pi$ (sign discrepancy) in
    `dixit_maji_rem_erratum`, at $m = 3, N = 1, \alpha = 1, \beta = \pi^2$ ($\alpha\beta^N = \pi^{N+1}$
    parameter failure under both signs) in `dixit_maji_rem_param_erratum`, and at $m = 1, N = 1, \alpha = \beta = \pi$
    in `dixit_maji_rem_m_one_erratum` ([`ErrataSpecialCases.lean`](Papers/arxiv_2107_06457/ErrataSpecialCases.lean));
    repaired for odd $m \ge 3$ in `dixit_maji_rem` ([`Multisection.lean`](Papers/arxiv_2107_06457/Multisection.lean)).

### 1.13 Proposition 3.14 (`Atul_Herglotz`, `main.tex:958–961`)

- **Source statement**: `main.tex:958–961` writes the right-hand side of Proposition 3.14 as
  $$-2 \sum_{k=1}^{m-1} (-1)^k \zeta(2k + 1)\,\zeta(2m - 2k - 1)\,\alpha^{k - m}\beta^{-k}.$$
- **Note**: In the convolution of $\sum_{n=1}^\infty \frac{1/n}{(n^2/\beta)^k} = \beta^k \zeta(2k+1)$
  and $\sum_{n=1}^\infty \frac{1/n}{(n^2/\alpha)^{m-k}} = \alpha^{m-k}\zeta(2(m-k)+1)$ (as the
  paper's own proof at `main.tex:1466` derives), the second zeta factor is $\zeta(2m - 2k + 1)$,
  not $\zeta(2m - 2k - 1)$. With $\zeta(2m - 2k - 1)$, the $k = m - 1$ term for every $m \ge 2$
  evaluates $\zeta(1)$ at the simple pole of $\zeta$, and no finite complex value $c$ substituted
  for $\zeta(1)$ can satisfy the formula simultaneously at $m = 2$ (which forces $c = \zeta(3)$)
  and $m = 3$ (which forces $\zeta(5) c = \zeta(3)^2$).
- **Counterexample and formalization**: Disproved in `herglotz_prop_erratum`
  ([`ErrataSpecialCases.lean`](Papers/arxiv_2107_06457/ErrataSpecialCases.lean)); repaired in `dixit_gupta_kumar_herglotz`
  ([`HurwitzHerglotz.lean`](Papers/arxiv_2107_06457/HurwitzHerglotz.lean)).

---

### 2. Minor Typographical Misprints (Corrected in Companion Modules)

1. **`main.tex:243–244` (Dedekind eta infinite product dummy variable)**: Prints $e^{-2\alpha n}$,
   $e^{-2\beta n}$, and $e^{2\pi i n \omega}$ inside $\prod_{m=1}^\infty$ (formalized with a
   consistent index $m$ in `dedekind_eta_modular_invariance` in
   [`RamanujanIdentities.lean`](Papers/arxiv_2107_06457/RamanujanIdentities.lean)).
2. **`main.tex:248` (Eisenstein/divisor expansion)**: Prints $m^{2n-1}$ and $d^{-(2n-1)}$ instead of
   $2n + 1$ (also formally disproved in Section 1.4).
3. **`main.tex:456, 477` (3-fold algebra sketch)**: Two occurrences of $\psi_x$ in
   $\zeta_{y, b\cdot\psi_x\cdot\psi_z}$ are misprinted as $\psi_y$; the statement of Theorem 2.2
   (`eq:3terms`, `main.tex:389`) and proof (`main.tex:1098`) are unaffected (formalized in
   `dirichletConv_tsum_three` in [`InfiniteConv.lean`](Papers/arxiv_2107_06457/InfiniteConv.lean)).
4. **`main.tex:529`, `557`, `1183`, `1198` (Bernoulli & Euler notation typos)**:
   - `eq:Bernoulli 2 terms` (`main.tex:529`) prints $e^{2i\pi n y_2}$ instead of $e^{2i\pi m y_2}$
     in the first sum over $m \in \mathbb{Z}\setminus\{0\}$ (repaired in `bernoulli_two_fold_conv`).
   - `main.tex:557` prints $\frac{2}{e^x + 1} e^{zx}$ instead of $\frac{2}{e^z + 1} e^{zx}$ in
     the defining generating function for Euler polynomials $E_n(x)$.
   - `main.tex:1183` prints $\mathcal{B}_{N+1}(y_2)$ twice instead of $\mathcal{B}_{N+1}(y_1)$ in
     the last term (already corrected by the authors on `main.tex:1187`).
   - `main.tex:1198` prints $\mathcal{B}_k(y_i)$ instead of $\mathcal{B}_{k_i}(y_i)$ and
     $\omega_i/\omega_j$ instead of $\omega_j/\omega_i$ (formalized properly in `bernoulli_n_fold_conv`).
5. **`main.tex:839` (Bessel zero subscript typo)**: Prints $j_{-\frac{3}{2}, n} = \frac{\pi}{2}(2n - 1)$
   instead of $j_{-\frac{1}{2}, n} = \frac{\pi}{2}(2n - 1)$ (formalized in
   `besselJOrderZero_neg_one_half_eq` in [`BesselZeta.lean`](Papers/arxiv_2107_06457/BesselZeta.lean)).
6. **`main.tex:1137` ($\mu$-ratio proof step)**: After dividing `main.tex:1132–1133` by
   $\alpha^{N+1}$ with $\mu = \beta/\alpha$, the $\zeta(2N+2)$ coefficient on `main.tex:1137` is
   printed as $\frac{\mu^{N+1} + (-1)^{N+1}}{2}$ instead of $\frac{1 + (-\mu)^{N+1}}{2}$ (a
   discrepancy persisting after negating both sides on `main.tex:1142`, as documented in
   Section 1.6).
7. **`main.tex:1367` (Hurwitz zeta argument order)**: Writes $\zeta_H(x; 2k)\,\zeta_H(y; 2N + 2 - 2k)$
   with swapped $(s; x)$ argument order relative to the definition $\zeta_H(s; x)$ (`main.tex:862`)
   and Theorem 3.11 (`main.tex:879`).
8. **`main.tex:1406` (Multisection proof denominator)**: Prints $z^{2m} + \beta z^{2m}$ in the
   denominator instead of $n^{2m} + \beta z^{2m}$ (corrected to $n^{2m} + \beta\tilde{z}^{2m}$ in
   the next equality).
9. **`main.tex:1451–1471` (Higher Herglotz proof typos)**: Prints interior
   $-\psi(-\dots)$ instead of $+\psi(-\dots)$ throughout (`L1451–1469`; the outer $-\frac{1}{2}$
   prefactor is correct), inserts a spurious $\imath$ into $\psi(\pm\imath\sqrt{\alpha z})$ for
   $\psi_{y,b}(z)$ (`L1456–1458`, where the true argument is $\pm\sqrt{\alpha z}$ before evaluating
   at $z = x_n = -n^2/\beta$ in `L1464`), prints $n^{N+2}$ instead of $n^{2N+3}$ (`L1467, 1469`),
   prints $\sqrt{\beta/\alpha}$ instead of $\sqrt{\alpha/\beta}$ in the first sum (`L1467`,
   $(-\beta)^{N+1}$, whereas the second sum `L1469`, $\alpha^{N+1}$, rightly carries
   $\sqrt{\beta/\alpha}$), and restricts `L1465` to $\alpha, \beta \in \mathbb{R}^+$ (with
   $N = m - 1$, whereas `dixit_gupta_kumar_herglotz` holds for $\mathrm{Re}\,\alpha,
   \mathrm{Re}\,\beta > 0$).

## Source & Attribution

- **Title**: *Dirichlet Series Under Standard Convolutions: Variations on Ramanujan's Identity for Odd Zeta Values*
- **Author(s)**: Parth Chavan, Sarth Chavan, Christophe Vignat, Tanay Wakhare
- **Copyright**: Copyright © 2022 Parth Chavan, Sarth Chavan, Christophe Vignat, Tanay Wakhare (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.06457 (`arXiv:2107.06457v3`); DOI: https://doi.org/10.1007/s11139-022-00624-x; The Ramanujan Journal
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, theorem, proposition, corollary, remark, and proof in
`main.tex` (17 core items plus Remark 3.13 and Section 4 proofs)
is formalized inside `namespace Papers.arxiv_2107_06457` **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms and no open-conjecture
assumptions.

Thirteen statement discrepancy groups and several minor typographical misprints in the source
manuscript are documented in [Formalization Notes](#formalization-notes): each statement discrepancy is shown not to hold as stated by
compiling genuine-carrier counterexamples across [`Errata.lean`](Papers/arxiv_2107_06457/Errata.lean) (15 counterexamples,
Sections 1–3.1.2) and [`ErrataSpecialCases.lean`](Papers/arxiv_2107_06457/ErrataSpecialCases.lean) (9 counterexamples,
Sections 3.1.3–3.5), paired with its amended statement proved in the companion modules.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2107_06457.lean`](Papers/arxiv_2107_06457/) | Top-level umbrella exporting all 12 modules |
| [`Defs.lean`](Papers/arxiv_2107_06457/Defs.lean) | Finite/infinite Dirichlet series (`dirichletFiniteSum`, `dirichletSeries`), zeta generating functions (`zetaGenFunFinite`, `zetaGenFun`), 2-fold and $n$-fold Cauchy convolutions (`dirichletConv`, `iteratedDirichletConv`) |
| [`FiniteConv.lean`](Papers/arxiv_2107_06457/FiniteConv.lean) | Rational/polynomial partial-fraction sum-to-product identities and finite 2-fold, 3-fold, and $n$-fold Dirichlet convolution linearization |
| [`InfiniteConv.lean`](Papers/arxiv_2107_06457/InfiniteConv.lean) | Infinite generating-function series (`zetaGenFun_eq_tsum_dirichletSeries`), generating-function product identities (`zetaGenFun_sum_prod`, `zetaGenFun_n_prod`), and 2-fold/3-fold/$n$-fold infinite convolution theorems |
| [`RamanujanIdentities.lean`](Papers/arxiv_2107_06457/RamanujanIdentities.lean) | Generalized Ramanujan identity (`generalized_ramanujan_identity`, repaired `generalized_ramanujan_ratio`), repaired Berndt–Straub `coth` identity, Ramanujan's $\zeta(2n+1)$ formula (`ramanujan_odd_zeta`, `ramanujan_n_neg_one`), repaired Lerch identity (`lerch_odd_zeta`), Dedekind eta modularity & repaired log form, Eisenstein divisor series, and repaired `Ramanujan_zeta` |
| [`BernoulliFourier.lean`](Papers/arxiv_2107_06457/BernoulliFourier.lean) | Bernoulli polynomial Fourier series, Oberhettinger's cosine expansion (`[0, 1]`), and $\psi_x(z)$ and Oberhettinger's sine expansion (`(0, 1)`) |
| [`BernoulliEuler.lean`](Papers/arxiv_2107_06457/BernoulliEuler.lean) | Repaired $n$-fold and 2-fold Bernoulli polynomial convolutions (`bernoulli_n_fold_conv`, `bernoulli_two_fold_conv`, plus $N = 1$ versions on `(0, 1)`), integral representation of Euler polynomials (`integral_bernoulliFun_eq_eulerFun`), and repaired $n$-fold Euler polynomial convolution (`euler_n_fold_conv`) |
| [`DivisorZeta.lean`](Papers/arxiv_2107_06457/DivisorZeta.lean) | Double-index Dirichlet convolution (`dirichletConv_tsum_two_double`), divisor collapse identities, repaired shifted divisor-zeta convolution (`shifted_zeta_divisor_convolution`), zeta-squared convolution (`zeta_sq_convolution`), and equivalence with the Dixit–Gupta identity via `koshliakovOmega` |
| [`BesselZeta.lean`](Papers/arxiv_2107_06457/BesselZeta.lean) | Bessel zeta function (`besselZeta`), general Bessel zeta convolution (`bessel_zeta_convolution`), $\nu = 1/2$ specialization, and repaired $\nu = 3/2$ and $\nu = -1/2$ corollaries |
| [`HurwitzHerglotz.lean`](Papers/arxiv_2107_06457/HurwitzHerglotz.lean) | Digamma difference generating function, Hurwitz zeta Ramanujan identity (`hurwitz_ramanujan_identity`), repaired higher Herglotz transformation (`dixit_gupta_kumar_herglotz`), and $m = 1$ modular corollary (`herglotz_m_one_cor`) |
| [`Multisection.lean`](Papers/arxiv_2107_06457/Multisection.lean) | Odd-order ($3 \le m$) cotangent/coth multisection identities, repaired multisection convolution (`dixit_multisection_convolution`), and repaired Dixit–Maji identity (`dixit_maji_rem`) |
| [`Errata.lean`](Papers/arxiv_2107_06457/Errata.lean) | Fifteen formal genuine-carrier counterexamples disproving statement discrepancies in Sections 1–3.1.2 of `main.tex` |
| [`ErrataSpecialCases.lean`](Papers/arxiv_2107_06457/ErrataSpecialCases.lean) | Nine formal genuine-carrier counterexamples disproving statement discrepancies in Sections 3.1.3–3.5 of `main.tex` |

## Statement Mapping

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Theorem 1.1 (`thm`, `eq:Ramanujan_main`, L186–195) | `ramanujan_odd_zeta`, `ramanujan_n_neg_one` | Proved faithfully |
| Berndt–Straub `coth` identity (L207–213) | `ramanujan_coth_identity`; counterexample `ramanujan_coth_identity_erratum` | Repaired prefactor `+2^(2n+1)` (see `## Formalization Notes`) |
| Equation `eq1.1` (Lerch's formula, L223–227) | `lerch_odd_zeta`; counterexamples `lerch_eq1_pole_at_zero`, `lerch_eq1_even_counterexample` | Repaired for odd `n` (see `## Formalization Notes`) |
| Dedekind eta modularity & log form (L240–245) | `dedekind_eta_modular_invariance`, `ramanujan_eta_log_identity`; counterexample `eta_log_sign_erratum` | Modularity faithful; log sign repaired (see `## Formalization Notes`) |
| Divisor series identity (L247–250) | `ramanujan_series_pow_eq_tsum_sigma`, `ramanujan_series_inv_pow_eq_tsum_sigma`; counterexample `ramanujan_series_inv_pow_erratum` | `2n - 1` exponent typo repaired to `2n + 1` (see `## Formalization Notes`) |
| Proposition 2.1 (`Ramanujan_zeta`, L290–297) | `ramanujan_zeta_convolution`; counterexamples `ramanujan_zeta_prop_zero_erratum`, `ramanujan_zeta_prop_erratum_one`, `ramanujan_zeta_prop_erratum_two` | Repaired with `1 ≤ n`, `(-1)^k`, `ζ(2k)` (see `## Formalization Notes`) |
| Generating function expansion (`gf`, `notation2`, L309–319) | `zetaGenFun_eq_tsum_dirichletSeries` | Proved faithfully |
| Lemma (`lem:Lemma`, L1012–1019, `eq:Lemma_identity`, `eq:psi`) | `zetaGenFun_sum_prod`, `zetaGenFun_n_prod` | Proved faithfully |
| Theorem 2.2 (`main_theorem`, `eq:2terms`, `eq:3terms`, L364–393) | `dirichletConv_tsum_two`, `dirichletConv_tsum_two_of_bound`, `dirichletConv_tsum_three`, `iteratedDirichletConv_tsum` | Proved faithfully |
| Theorem 3.1 (`thm:Generalized Ramanujan`, L498–509) | `generalized_ramanujan_identity` | Proved faithfully (`1 ≤ N`) |
| Theorem 3.1 `μ`-ratio identity (L511–517, L1137–1144) | `generalized_ramanujan_ratio`; counterexample `generalized_ramanujan_ratio_erratum` | Repaired coefficient `-(1 + (-μ)^(N+1))/2` (see `## Formalization Notes`) |
| Oberhettinger `(1.51)`, `(1.53)` & `ψ_x(z)` (L521–554, L1148–1167) | `oberhettinger_cos_hasSum`, `oberhettinger_cos_eq`, `psi_bernoulli_genfun`, `tendsto_oberhettinger_sin`; counterexamples `oberhettinger_sin_zero_erratum`, `psi_bernoulli_zero_erratum` | `(1.51)` on `[0, 1]`; `(1.53)` & `ψ_x(z)` on `(0, 1)` (see `## Formalization Notes`) |
| Theorem 3.2 (`thm:Bernoulli n terms`, `eq:Bernoulli 2 terms`, L527–542) | `bernoulli_n_fold_conv`, `bernoulli_two_fold_conv`, `bernoulli_n_fold_conv_one_tsum`, `bernoulli_n_fold_conv_one`, `bernoulli_two_fold_conv_one`; counterexamples `bernoulli_n_terms_index_erratum`, `bernoulli_n_terms_one_zero_erratum` | Repaired index sum `∑ k_i = N + n - 1` (`2 ≤ N` on `[0, 1]`, `N = 1` on `(0, 1)`) |
| Corollary 3.3 (`cor:Euler`, L560–571) | `integral_bernoulliFun_eq_eulerFun`, `euler_n_fold_conv`; counterexamples `euler_cor_pow_erratum`, `euler_cor_index_erratum` | Repaired prefactor `2^(N + 2n)` & index sum (see `## Formalization Notes`) |
| Theorem 3.4 (`thm:twoindicesgeneral`, L586–594) | `dirichletConv_tsum_two_double`, `dirichletConv_tsum_two_double_of_bound` | Proved faithfully |
| Corollary 3.5 (`cor:zetasquare`, L621–629) & Dixit–Gupta equivalence (L630–678) | `zeta_sq_convolution`, `koshliakovOmega`, `dixit_gupta_equiv_zeta_sq` | Proved faithfully |
| Corollary 3.6 (`cor:shifted zeta`, L730–740) | `shifted_zeta_divisor_convolution`; counterexample `shifted_zeta_positive_cd_erratum` | Repaired for `c, d ≤ 0`, `α, β ≠ 0` (see `## Formalization Notes`) |
| Theorem 3.7 (`thm:The-Bessel-zeta`, L786–792) | `bessel_zeta_convolution` | Proved faithfully |
| Corollary 3.8 (`ν = 1/2`, L793–805) | `besselZeta_one_half`, `bessel_zeta_one_half_eq_ramanujan` | Proved faithfully |
| Corollary 3.9 (`ν = 3/2`, L818–833) | `bessel_zeta_three_halves`; counterexample `bessel_three_halves_erratum` | Amended signs, `/ 2` factors, `z_n^{2N}` (see `## Formalization Notes`) |
| Corollary 3.10 (`ν = -1/2`, L835–857) | `bessel_zeta_neg_one_half`; counterexample `bessel_neg_one_half_erratum` | Amended constant cancellation & `/ 2` factors (see `## Formalization Notes`) |
| Theorem 3.11 (`thm:Hurwitz`, `eq:Hurwitz_main`, L875–882) | `hurwitz_ramanujan_identity`, `hurwitz_ramanujan_identity_of_pos` | Proved faithfully |
| Theorem 3.12 (`Dixit_thm`, `eq:multisection`, L920–936) | `multisection_cot_identity`, `multisection_coth_identity`, `dixit_multisection_convolution`; counterexamples `multisection_thm_erratum`, `multisection_m_one_erratum` | Repaired `3 ≤ m` odd & sign `(-1)^((m+1)/2)` (see `## Formalization Notes`) |
| Remark 3.13 (`rem3.13`, `eq:Atul`, L937–952) | `dixit_maji_rem`; counterexamples `dixit_maji_rem_erratum`, `dixit_maji_rem_m_one_erratum`, `dixit_maji_rem_param_erratum` | Repaired `3 ≤ m` odd, `α * β^m = π^(m+1)`, & Bernoulli sign (see `## Formalization Notes`) |
| Proposition 3.14 (`Atul_Herglotz`, L958–961) | `dixit_gupta_kumar_herglotz`; counterexample `herglotz_prop_erratum` | Repaired index `ζ(2m - 2k + 1)` (see `## Formalization Notes`) |
| Corollary 3.15 (`m = 1` modular relation, L964–967) | `herglotz_m_one_cor` | Proved faithfully |
