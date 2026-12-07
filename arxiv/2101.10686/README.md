# Maclaurin's Series Expansions for Powers of Inverse (Hyperbolic) Sine and Tangent Functions

> This formalization is of v8 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Bai-Ni Guo, Dongkyu Lim, and Feng Qi**, *"Maclaurin's series expansions
for positive integer powers of inverse (hyperbolic) sine and related functions, specific values of
partial Bell polynomials, and two applications"*, `arXiv:2101.10686v8`.

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` of
Bai-Ni Guo, Dongkyu Lim, and Feng Qi, *"Maclaurin's series expansions for positive integer powers
of inverse (hyperbolic) sine and related functions, specific values of partial Bell polynomials,
and two applications"*, `arXiv:2101.10686v8`. Each discrepancy is accompanied by a compiling Lean 4
counterexample on genuine real/combinatorial carriers together with the amended theorem.

---

### 1. Theorem 5.1, Equation (5.1) (`main.tex` lines 471–476): Radius of Convergence $|t| < 1$ vs. $|t| < \infty$

- **Source location (`arXiv:2101.10686v8`)**: Section 5, Theorem 5.1, lines 472–475, equation (5.1).
- **Note**: Theorem 5.1 states the Maclaurin series expansion
  $$\left(\frac{\mathrm{arcsinh}\, t}{t}\right)^m
    = 1 + \sum_{k=1}^{\infty} \frac{Q(m, 2k; 2)}{\binom{m + 2k}{m}} \frac{(2t)^{2k}}{(2k)!}$$
  for $m \in \mathbb{N}$ and $|t| < \infty$. Because $\mathrm{arcsinh}\, z = \ln(z + \sqrt{1 + z^2})$
  has branch-point singularities at $z = \pm \mathrm{i}$, the Maclaurin series of
  $(\mathrm{arcsinh}\, t / t)^m$ has radius of convergence $1$ and diverges for $|t| > 1$ (for
  instance, at $m = 2$, $Q(2, 2k; 2) = (-1)^k (k!)^2$, so the $k$-th term has magnitude
  $\frac{2 \cdot (4 t^2)^k}{(2k + 2)\binom{2k}{k}} \sim \frac{\sqrt{\pi k}}{2k + 2} |t|^{2k} \to \infty$
  whenever $|t| > 1$; note also Remark 7.18 on line 1185, which states $|t| < 1$ for the
  differentiated series).
- **Lean counterexample**: `Papers.arxiv_2101_10686.not_summable_arsinh_div_pow_at_two`
  (`Papers/arxiv-2101.10686/InverseHyperbolicSineSeries.lean`) proves that at $m = 2$ and $t = 2$,
  every term for $k \ge 1$ has absolute value $\ge 1$, so the series is not summable.
- **Formalized statement**: `Papers.arxiv_2101_10686.hasSum_arsinh_div_pow`
  (`Papers/arxiv-2101.10686/InverseHyperbolicSineSeries.lean`) proves the expansion on the domain
  $|t| < 1$ (and all remaining identities in Theorem 5.1 and Corollary 5.1 are proved on $|t| < 1$
  and $0 \le t < 1$ respectively).

---

### 2. Theorem 5.1, Equation (5.3) (line 483) and Corollary 5.1, Equation (5.14) (line 641): Prefactor $1 / 4$ vs. $1 / 8$

- **Source location (`arXiv:2101.10686v8`)**: Section 5, Theorem 5.1, line 483, equation (5.3);
  proof line 601; Corollary 5.1, line 641, equation (5.14); Section 7, Remark 7.7, line 901; and
  Remark 7.18, lines 1191 and 1205.
- **Note**: On line 578 of the proof of Theorem 5.1, equating the coefficient of $a^2$ gives
  $$\left[\sum_{\ell=2}^{\infty} (-1)^{\ell - 2} \binom{\ell}{2}
      \frac{(\mathrm{arcsinh}\, t)^{\ell + 1}}{(\ell + 1)!}\right] 2^2
    = \frac{2}{3} t^3 + \sum_{k=3}^{\infty} Q(3, k - 2; 3) \frac{2^k t^{k+1}}{(k + 1)!}.$$
  Dividing by $2^2 = 4$ and rewriting $2^k t^{k+1} = \frac{1}{2} (2t)^{k+1}$ gives line 601:
  $$\sum_{\ell=0}^{\infty} (-1)^\ell \binom{\ell + 2}{2}
      \frac{(\mathrm{arcsinh}\, t)^{\ell + 3}}{(\ell + 3)!}
    = \frac{1}{6} t^3 + \frac{1}{8} \sum_{k=3}^{\infty} Q(3, k - 2; 3) \frac{(2t)^{k+1}}{(k + 1)!}.$$
  Since $\binom{\ell + 2}{2} = \frac{(\ell + 1)(\ell + 2)}{2}$, multiplying both sides by $2$ to
  obtain $(\ell + 1)(\ell + 2)$ on the left multiplies *both* right-hand terms by $2$, yielding
  $\frac{1}{3} t^3 + \frac{1}{4} \sum_{k=3}^{\infty} \dots$, whereas equation (5.3) multiplies
  $\frac{1}{6} t^3$ by $2$ to get $\frac{1}{3} t^3$ while leaving the series prefactor as
  $\frac{1}{8}$. The same factor carries over into Corollary 5.1 equation (5.14) ($-1 / 8$ instead
  of $-1 / 4$), Remark 7.7 line 901, and Remark 7.18 lines 1191 and 1205.
- **Lean counterexamples**: `Papers.arxiv_2101_10686.arsinh_series_id_two_paper_coeff_false`
  and `Papers.arxiv_2101_10686.upperIncompleteGamma_three_arsinh_paper_coeff_false`
  (`Papers/arxiv-2101.10686/InverseHyperbolicSineSeries.lean`) prove that at
  $t = 1 / 2 \in [0, 1)$, both the printed $1 / 8$ identity in equation (5.3) and the printed
  $-1 / 8$ identity in equation (5.14) fail.
- **Amended statements**: `Papers.arxiv_2101_10686.hasSum_arsinh_series_id_two`,
  `Papers.arxiv_2101_10686.hasSum_upperIncompleteGamma_three_arsinh`, and
  `Papers.arxiv_2101_10686.hasSum_upperIncompleteGamma_three_sinh`
  (`Papers/arxiv-2101.10686/InverseHyperbolicSineSeries.lean`) prove the identities with prefactors
  $1 / 4$ and $-1 / 4$.

---

### 3. Theorem 4.1, Equation (4.1) (lines 416–423) and Remark 7.4 (lines 815–820): Endpoint $\theta = \pi$ in the Quotient Form

- **Source location (`arXiv:2101.10686v8`)**: Section 4, Theorem 4.1, lines 416–423, equation (4.1),
  and Section 7, Remark 7.4, lines 815–820.
- **Note**: On line 448 of the proof of Theorem 4.1, the poly-logarithmic integral is
  evaluated in unfactored form with $(\ln \sin(\theta / 2))^{\ell - p}$ ($0 \le p \le \ell \le
  j - k - 1$), which is well-defined and valid on the entire stated interval $0 < \theta \le \pi$
  (using $0^0 = 1$ at $\theta = \pi$ when $\ell = p$). On lines 460–462 and in the displayed theorem
  statement (4.1), $(\ln \sin(\theta / 2))^{\ell - p}$ is rewritten as the quotient
  $(\ln \sin(\theta / 2))^\ell / (\ln \sin(\theta / 2))^p$. At the endpoint $\theta = \pi$,
  $\sin(\pi / 2) = 1$ and $\ln \sin(\pi / 2) = 0$, so whenever $j \ge k + 2$ ($\ell \ge 1$) the
  terms with $1 \le p \le \ell$ divide by $(\ln \sin(\pi / 2))^p = 0$ (and for $p = \ell \ge 1$ form
  nonzero $0^0 = 1$ contributions rewritten as $0 / 0$).
- **Lean counterexample**: `Papers.arxiv_2101_10686.logSine_paper_at_pi_false`
  (`Papers/arxiv-2101.10686/LogSineSeries.lean`) proves that at $j = 3, k = 1, \theta = \pi$, the
  literal quotient series disagrees with $\mathrm{Ls}_3^{(1)}(\pi)$.
- **Amended statements**: `Papers.arxiv_2101_10686.hasSum_logSine_Ioc` and `Papers.arxiv_2101_10686.hasSum_logSineBasic_Ioc`
  (`Papers/arxiv-2101.10686/LogSineSeries.lean`) prove the unfactored $(\ln \sin(\theta / 2))^{\ell - p}$
  representation on the full interval $0 < \theta \le \pi$, and `Papers.arxiv_2101_10686.hasSum_logSine` and
  `Papers.arxiv_2101_10686.hasSum_logSineBasic` prove the literal printed quotient representation on $0 < \theta < \pi$.

---

### 4. Remark 7.4 (`main.tex` lines 810–811): Denominator $(2k + 1)!$ vs. $2k + 1$ in $\mathrm{arcsinh}\, x / x$

- **Source location (`arXiv:2101.10686v8`)**: Section 7, Remark 7.4, lines 810–811.
- **Note**: Specializing Theorem 5.1 equation (5.1) to $m = 1$ using
  $Q(1, 2k; 2) = (2k)! \binom{(2k - 1)/2}{2k}$ cancels $(2k)!$ against the denominator $(2k)!$,
  leaving $\binom{1 + 2k}{1} = 2k + 1$ in the denominator (just as in the companion $\arcsin t / t$
  specialization on lines 805–807). Line 811 instead prints $(2k + 1)!$ in the denominator:
  $$\frac{\mathrm{arcsinh}\, x}{x}
    = 1 + \sum_{k=1}^{\infty} \binom{\frac{2k - 1}{2}}{2k} \frac{(2x)^{2k}}{(2k + 1)!}.$$
- **Lean counterexample**: `Papers.arxiv_2101_10686.arsinh_div_self_remark_7_4_paper_false`
  (`Papers/arxiv-2101.10686/InverseHyperbolicSineSeries.lean`) proves that at $x = 1 / 2 \in (-1, 1)$,
  the printed series with $(2k + 1)!$ does not sum to $\mathrm{arcsinh}(1 / 2) / (1 / 2)$.
- **Formalized statement**: `Papers.arxiv_2101_10686.hasSum_arsinh_div_self_binom`
  (`Papers/arxiv-2101.10686/InverseHyperbolicSineSeries.lean`) proves the specialization with
  denominator $2k + 1$ for all $|x| < 1$.

---

### 5. Remarks 7.10 & 7.11, Equations (7.8) & (7.10) (lines 979–980 & 1027–1028): Omitted Factor $(2k + n - 1)!$

- **Source location (`arXiv:2101.10686v8`)**: Section 7, Remark 7.10, lines 978–981, equation (7.8),
  and Remark 7.11, lines 1026–1029, equation (7.10).
- **Note**: On line 975 (and line 1023), $(\arctan t)^n / n!$ is expanded via Faà di Bruno's
  formula as $\sum_{m=0}^{\infty} B_{m+n, n}(\dots) \frac{t^{m+n}}{(m+n)!}$, whereas equation (6.1)
  expands $(\arctan t)^n / n!$ as $\sum_{k=0}^{\infty} (-1)^k c(n, k) \frac{t^{2k+n}}{2k+n}$ (with
  $2k + n$ rather than $(2k + n)!$ in the denominator). Equating coefficients of $t^{2k+n}$ gives
  $$\frac{B_{2k+n, n}(\dots)}{(2k + n)!} = \frac{(-1)^k c(n, k)}{2k + n}
    \implies B_{2k+n, n}(\dots) = (-1)^k (2k + n - 1)! \, c(n, k),$$
  whereas equations (7.8) and (7.10) equate coefficients of $\frac{t^{k+n}}{k+n}$ directly and omit
  the factorial factor $(2k + n - 1)!$.
- **Lean counterexamples**: `Papers.arxiv_2101_10686.expBellPoly_arctan_paper_false` and
  `Papers.arxiv_2101_10686.expBellPoly_artanh_paper_false` (`Papers/arxiv-2101.10686/BellPolynomialValues.lean`) prove
  that at $n = 1, k = 1$, $B_{3, 1}(0!, 0, \mp 2!) = \mp 2 \ne \mp 1$.
- **Amended statements**: `Papers.arxiv_2101_10686.expBellPoly_arctan_even` and `Papers.arxiv_2101_10686.expBellPoly_artanh_even`
  (`Papers/arxiv-2101.10686/BellPolynomialValues.lean`) prove the closed-form evaluations with the
  factor $(2k + n - 1)!$.

---

### 6. Remark 7.17, Equation (7.14) (line 1159): Double Sum Over $1 \le q \le p - 2k$ vs. Single Constraint $q + 2k = p$

- **Source location (`arXiv:2101.10686v8`)**: Section 7, Remark 7.17, lines 1153–1160, equation (7.14).
- **Note**: Line 1153 derives the $t^p / p!$ ($p \ge 3$) coefficient of $(\arccos t)^m$ as
  the single constrained sum over pairs $(q, k) \in \mathbb{N}^2$ satisfying $q + 2k = p$:
  $$\sum_{\substack{q + 2k = p \\ q, k \in \mathbb{N}}}
      (-4)^k (-1)^q q! \binom{m}{q} \left(\frac{\pi}{2}\right)^{m - q} Q(q, p - q; 2).$$
  In the displayed equation (7.14) on line 1159, this single constraint $q = p - 2k$ ($1 \le k \le
  \lfloor (p - 1)/2 \rfloor$) is rewritten as an inner range sum $\sum_{k=1}^{\infty} (-4)^k
  \sum_{q=1}^{p - 2k} \dots$, which includes extra terms with $q < p - 2k$ whenever $p \ge 5$.
- **Lean counterexample**: `Papers.arxiv_2101_10686.arccos_pow_remark_7_17_paper_coeff_false`
  (`Papers/arxiv-2101.10686/InverseSineSeries.lean`) proves that at $m = 1, p = 5$, the printed
  double sum evaluates to $-12 Q(1, 4; 2)$, whereas the true coefficient is $-16 Q(1, 4; 2) = -9$.
- **Formalized statement**: `Papers.arxiv_2101_10686.hasSum_arccos_pow`
  (`Papers/arxiv-2101.10686/InverseSineSeries.lean`) proves the Maclaurin series of $(\arccos t)^m$
  on $|t| < 1$ using the exact $q = p - 2k$ ($1 \le k \le \lfloor (p - 1)/2 \rfloor$) coefficient
  from line 1153.

## Source & Attribution

- **Title**: Maclaurin's series expansions for positive integer powers of inverse (hyperbolic) sine
  and related functions, specific values of partial Bell polynomials, and two applications
- **Authors**: Bai-Ni Guo, Dongkyu Lim, and Feng Qi
- **Copyright**: Copyright © 2021 Bai-Ni Guo, Dongkyu Lim, and Feng Qi (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2101.10686v8 (`arXiv:2101.10686v8`), DOI:
  `10.2298/AADM210401017G`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind as
  set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2101.10686.lean` and
  `Papers/arxiv-2101.10686/*.lean`, together with `README.md`, are an AI-generated
  formalization adapted from the `arXiv:2101.10686v8` preprint: informal mathematical definitions,
  theorems, corollaries, remarks, and proofs have been translated and verified in Lean 4, with
  minor statement repairs documented in `## Formalization Notes`. No endorsement by, or affiliation with, the
  original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All declarations reside in `namespace Papers.arxiv_2101_10686` and are proved under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem`
axioms, and zero conditional conjecture hypotheses:

- **Sections 2–6**: Every theorem and corollary of `arXiv:2101.10686v8` — Theorem 2.1, Corollaries
  2.1 and 2.2, Theorem 3.1, Theorem 4.1, Theorem 5.1, Corollary 5.1, and the Section 6.1–6.2
  Maclaurin series for $(\arctan t)^n / n!$ and $(\mathrm{arctanh}\, t)^n / n!$ — is proved on
  canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Real.arcsin`, `Real.arccos`,
  `Real.arsinh`, `Real.arctan`, `Real.artanh`, `Nat.signedStirlingFirst`, `Ring.choose`,
  `ordBellPoly`, `Real.logSine`, `Real.logSineBasic`, `Real.upperIncompleteGamma`).
- **Upper incomplete gamma domain**: In Corollary 5.1 and Remark 7.7, the composites
  $\Gamma(m, \mathrm{arcsinh}\, t)$ and $\Gamma(m, t)$ are formalized for $0 \le t < 1$ (and
  $0 \le t$ with $\sinh t < 1$) on `Real.upperIncompleteGamma`, matching the nonnegative lower
  integration limit in equation (1.5) of `arXiv:2101.10686v8`.
- **Section 7 remarks**: All new specializations and series identities derived in Section 7 are
  formalized, including Remark 7.4 ($m = 1$ for $\arcsin t / t$ and $\mathrm{arcsinh}\, x / x$, and
  $k = 0$ for $\mathrm{Ls}_j(\theta)$), Remark 7.5 ($(\arcsin x / x)^2$ and
  $Q(2, 2k; 2) = (-1)^k (k!)^2$), Remark 7.7 ($e^t$ and $\Gamma(m, t)$ in powers of $\sinh t$),
  Remarks 7.10 & 7.11 (Bell polynomial scaling, $B_{n,k}(c, 1, 0, \dots)$, and evaluations on the
  $\arctan$/$\mathrm{arctanh}$ derivative sequences), Remark 7.14 ($e^{2a \arcsin x}$), Remark
  7.16 (shifted-index Stirling sum for $Q(m, k; \alpha)$), Remark 7.17 ($(\arccos t)^m$), Remark
  7.18 ($(\mathrm{arcsinh}\, t)^m / \sqrt{1 + t^2}$ on real $|t| < 1$), and Remark 7.19
  ($(\pi / 3)^m$). Background survey formulas quoted from external literature in Remarks 7.6, 7.8,
  7.9, 7.13, and 7.15 (such as trigonometric Bell polynomials in Remark 7.6 or $(\mathrm{arcsec}\, x)^p$
  in Remark 7.15) and the formal complex-substitution restatements $-\mathrm{i}\arcsin(\mathrm{i} t)$
  in Remark 7.18 are outside the paper's proved real-variable results.
- **Statement discrepancies**: Six minor domain, prefactor, denominator, and summation-index
  discrepancies in `arXiv:2101.10686v8` are documented in `## Formalization Notes` together with compiling
  Lean counterexamples and sharp amended theorems.

## Module Structure

All paper declarations live in `namespace Papers.arxiv_2101_10686`:

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 & Section 5 combinatorics; Remarks 7.5, 7.16 | `Papers/arxiv-2101.10686/StirlingQ.lean` | `stirlingQ`, `stirlingQ_succ_eq_sum_stirlingFirst`, `arcsinhCoeffPoly`, `arcsinhShiftPoly`, `stirlingQ_one_two_mul_add_one` (Cor. 2.2), `stirlingQ_succ_two_mul_sub_one` (Cor. 2.2), `stirlingQ_two_two_mul` (Rem. 7.5), `stirlingQ_one_three_odd`, `stirlingQ_one_three_even` |
| Sections 2 & 5 generating functions; Remark 7.14 | `Papers/arxiv-2101.10686/ExpGenerating.lean` | `arcsinCoeffPoly`, `hasSum_exp_two_mul_arsinh`, `hasSum_exp_two_mul_arcsin`, `hasSum_exp_mul_arsinh_div_sqrt`, `hasSum_exp_mul_arsinh_sub_one_div_series` |
| Section 2; Remarks 7.4, 7.5, 7.17, 7.19 | `Papers/arxiv-2101.10686/InverseSineSeries.lean` | `hasSum_arcsin_div_pow` (Thm. 2.1), `hasSum_arcsin_pow_div_sqrt` (Cor. 2.1), `hasSum_arcsin_div_self_binom` (Rem. 7.4), `hasSum_arcsin_div_self_sq` (Rem. 7.5), `hasSum_arccos_pow` (Rem. 7.17), `hasSum_pi_div_three_pow` (Rem. 7.19) |
| Section 3; Remarks 7.10, 7.11 | `Papers/arxiv-2101.10686/BellPolynomialValues.lean` | `expBellPoly`, `expBellPoly_scale_mul`, `expBellPoly_linear_quad`, `expBellPoly_div_succ`, `expBellPoly_oertel_arcsin` (Thm. 3.1), `expBellPoly_arctan_even`, `expBellPoly_arctan_odd`, `expBellPoly_artanh_even`, `expBellPoly_artanh_odd` |
| Section 4; Remark 7.4 ($k = 0$) | `Papers/arxiv-2101.10686/LogSineSeries.lean` | `integral_pow_mul_log_pow`, `logSine_eq_integral_sin_half`, `hasSum_logSine_Ioc` (Thm. 4.1 on $(0, \pi]$), `hasSum_logSine` (Thm. 4.1 on $(0, \pi)$), `hasSum_logSineBasic_Ioc`, `hasSum_logSineBasic` |
| Section 5; Remarks 7.4, 7.7, 7.18 | `Papers/arxiv-2101.10686/InverseHyperbolicSineSeries.lean` | `hasSum_arsinh_div_pow` (Thm. 5.1), `hasSum_arsinh_series_id_one`, `hasSum_arsinh_series_id_two`, `hasSum_arsinh_series_id_three`, `hasSum_exp_arsinh`, `hasSum_upperIncompleteGamma_two_arsinh` (Cor. 5.1), `hasSum_upperIncompleteGamma_three_arsinh`, `hasSum_upperIncompleteGamma_add_one_arsinh`, `hasSum_arsinh_div_self_binom`, `hasSum_arsinh_pow_div_sqrt` |
| Section 6 | `Papers/arxiv-2101.10686/InverseTangentSeries.lean` | `arctanPowerCoeff`, `hasSum_arctan_pow_div_factorial`, `hasSum_arctan_pow_schwatt`, `hasSum_artanh_pow_div_factorial`, `hasSum_artanh`, `hasSum_arctan_sq_div_two`, `hasSum_arctan_cube_div_six`, `hasSum_artanh_sq_div_two`, `hasSum_artanh_cube_div_six` |
| Umbrella | `Papers/arxiv-2101.10686.lean` | Re-exports all seven modules above |
