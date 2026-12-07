# Unified Bernoulli-Euler Polynomials of Apostol Type (`arXiv:2102.00137v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms: `propext`,
`Classical.choice`, `Quot.sound`) of every definition, table entry, theorem, proposition,
corollary, and remark of Hacène Belbachir, Yahia Djemmada, and Slimane Hadj-Brahim, *Unified
Bernoulli-Euler polynomials of Apostol type* (`arXiv:2102.00137v1`), together with compiling
counterexamples and sharp amended statements for the mathematical statement discrepancies noted in
`## Formalization Notes`. All paper-specific declarations live inside
`namespace Papers.arxiv_2102_00137`.

## Formalization Notes

# Statement Discrepancies and Formalization Notes (`arXiv:2102.00137v1`)

All references below are to the compiled LaTeX source
`ijpa_12_Sep_2020.tex` of Hacène Belbachir, Yahia Djemmada, and
Slimane Hadj-Brahim, *Unified Bernoulli-Euler polynomials of Apostol type*, `arXiv:2102.00137v1`
(submitted 29 January 2021). Every mathematical discrepancy below is accompanied by a compiling
Lean 4 counterexample on genuine real, complex, or formal power-series carriers in
`Papers/arxiv_2102_00137/Errata.lean` satisfying all standing assumptions of the paper, together
with the corresponding amended theorem in `Papers/arxiv_2102_00137/`.

---

## Source & Attribution

- **Title**: *Unified Bernoulli-Euler polynomials of Apostol type*
- **Authors**: Hacène Belbachir, Yahia Djemmada, and Slimane Hadj-Brahim
- **Source**: [https://arxiv.org/abs/2102.00137](https://arxiv.org/abs/2102.00137) (`arXiv:2102.00137v1`, submitted 29 January 2021; `ijpa_12_Sep_2020.tex`)
- **Copyright**: Copyright © 2021 Hacène Belbachir, Yahia Djemmada, and Slimane Hadj-Brahim (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed on an "as-is" and "as-available" basis without warranties or representations of any kind, as set forth in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2102_00137.lean` and `Papers/arxiv_2102_00137/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from the source preprint: informal mathematical definitions, statements, and proofs have been translated into machine-checked Lean 4 code, with minor statement repairs documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Reusable prerequisites (`PaperLib`)**:
  - `PaperLib.NumberTheory.BernoulliPolynomial.ApostolPolynomial`: general $R$-linear umbral evaluation functional `Polynomial.umbralEval`, Apostol–Bernoulli and Apostol–Euler numbers, polynomials, formal generating series, and Appell/derivative/difference identities over characteristic-zero fields and $\mathbb{R}$.
  - `PaperLib.NumberTheory.BernoulliPolynomial.ApostolGenerating`: complex and real analytic generating kernels `apostolBernoulliGenKernel` and `apostolEulerGenKernel` and convergent Taylor series.
- **Statement repairs**: Three statement discrepancies in the compiled source (`` pole when $\lambda = \mu - 1, \mu \ne 2$ and convergence disks; Section 5 $\Upsilon_{n,k}$ column-1 parameter $\frac{\lambda}{1 - \mu}$ and factor $\frac{1}{2}$ on $-n(n - 1)\mu x^{n-2}$; Section 6 `` binomial index $\binom{n + 1}{k}$) are documented in `## Formalization Notes` with compiling disproofs in `Errata.lean` and sharp repaired proofs in `BasicAndGenerating.lean`, `ExplicitAndUpsilon.lean`, and `CalculusAndUmbral.lean`.

## Section-to-Module Mapping

All paper-specific declarations below are in `namespace Papers.arxiv_2102_00137`.

| Paper Section (`ijpa_12_Sep_2020.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| §1 Introduction (lines 57–70) | `PaperLib.NumberTheory.BernoulliPolynomial` | `Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial`, `hasSum_eulerFun_mul_pow_div_factorial` |
| §2 Determinantal representation (`\eqref{Apostol-Bernoulli}`, `\eqref{Apostol-Euler}`, Theorem 1, Corollary 1, lines 70–124) | `PaperLib.NumberTheory.BernoulliPolynomial.ApostolGenerating`, `Defs.lean`, `DeterminantAndRaabe.lean` | `hasSum_apostolBernoulliFun_of_pos`, `hasSum_apostolEulerFun_of_pos`, `Papers.arxiv_2102_00137.lambdaCoeff`, `Papers.arxiv_2102_00137.apostolDet`, `Papers.arxiv_2102_00137.pow_eq_sum_lambdaCoeff_mul_apostolDet`, `Papers.arxiv_2102_00137.real_pow_eq_sum_bernoulli_euler_det` |
| §3 Unified polynomials (Def. 1 ``, Table, Thm. 2 ``, `\eqref{expilcite-formula-representation}`, Remark, Proposition, lines 125–206) | `Defs.lean`, `BasicAndGenerating.lean`, `DeterminantAndRaabe.lean` | `Papers.arxiv_2102_00137.unifiedApostol`, `Papers.arxiv_2102_00137.unifiedApostolFun`, `Papers.arxiv_2102_00137.hasSum_unifiedApostolFun_of_pos`, `Papers.arxiv_2102_00137.unifiedApostolFun_one_zero`, `Papers.arxiv_2102_00137.unifiedApostolFun_one_two`, `Papers.arxiv_2102_00137.unifiedApostolFun_two_right`, `Papers.arxiv_2102_00137.unifiedApostolFun_zero_right`, `Papers.arxiv_2102_00137.unifiedApostolFun_add`, `Papers.arxiv_2102_00137.unifiedApostolFun_eq_sum`, `Papers.arxiv_2102_00137.unifiedApostolFun_zero_eq_sum`, `Papers.arxiv_2102_00137.unifiedApostolFun_eq_sum_lambdaCoeff_apostolDet` |
| §4 Generalized Raabe Theorem (`` & Raabe formulas, lines 207–234) | `DeterminantAndRaabe.lean` | `Papers.arxiv_2102_00137.sum_neg_one_pow_unifiedApostolFun_raabe`, `Papers.arxiv_2102_00137.sum_bernoulliFun_raabe`, `Papers.arxiv_2102_00137.sum_neg_one_pow_eulerFun_raabe` |
| §5 Explicit formulas (``, ``, $\Upsilon$ determinantal identity, lines 235–303) | `Defs.lean`, `ExplicitAndUpsilon.lean`, `Errata.lean` | `Papers.arxiv_2102_00137.unifiedApostolFun_eq_apostolEulerFun_sub`, `Papers.arxiv_2102_00137.unifiedApostolFun_eq_apostolEulerFun_apostolBernoulliFun`, `Papers.arxiv_2102_00137.upsilon`, `Papers.arxiv_2102_00137.sum_choose_upsilon_add_apostolDet` |
| §6 Derivation and integration (``, ``, ``, Remark, Cor. ``, ``, ``, lines 304–353) | `CalculusAndUmbral.lean`, `Errata.lean` | `Papers.arxiv_2102_00137.iteratedDeriv_unifiedApostolFun`, `Papers.arxiv_2102_00137.integral_unifiedApostolFun`, `Papers.arxiv_2102_00137.iteratedDeriv_bernoulliFun`, `Papers.arxiv_2102_00137.integral_bernoulliFun`, `Papers.arxiv_2102_00137.integral_unifiedApostolFun_add`, `Papers.arxiv_2102_00137.unifiedApostolFun_succ_sub_mul_eq` |
| §7 Umbral calculus identities (``, symmetric identity, lines 354–414) | `CalculusAndUmbral.lean` | `Papers.arxiv_2102_00137.umbralEval_unifiedApostolFun`, `Papers.arxiv_2102_00137.unifiedApostolFun_add_one`, `Papers.arxiv_2102_00137.sum_choose_pow_mul_unifiedApostolFun_eq` |
| Statement discrepancy counterexamples | `Errata.lean`, `## Formalization Notes` | `Papers.arxiv_2102_00137.not_exists_powerSeries_def1_at_two_three`, `Papers.arxiv_2102_00137.section5_thm3_counterexample_paper`, `Papers.arxiv_2102_00137.section5_thm3_rhs_factor_counterexample`, `Papers.arxiv_2102_00137.section6_cor_int1_counterexample` |

## 1. Simple Pole at $t = 0$ When $\lambda = \mu - 1$ ($\mu \ne 2$) and Convergence Disks

### Source locations (`arXiv:2102.00137v1`)

- Section 2, eq. `\eqref{Apostol-Bernoulli}` (`ijpa_12_Sep_2020.tex`, lines 72–74)
- Section 3, Definition 1, eq. `\eqref{EGP1}` and convergence conditions (`ijpa_12_Sep_2020.tex`,
  lines 128–142)
- Section 5, Theorem (``, eq. `\eqref{EGP18}`, lines 237–244) and
  Theorem (eq. `\eqref{EGP19}`, lines 259–266)

### Mathematical discrepancy

1. **Non-removable pole along $\lambda = \mu - 1$ for $\mu \ne 2$**: Definition 1 assumes
   $\lambda \in \mathbb{R}_+^*$ and $\mu \in \mathbb{R}_+ \setminus \{1\}$ and defines
   $\mathfrak{V}_n(x; \lambda; \mu)$ as the Maclaurin coefficients at $t = 0$ of
   \[
     \frac{2 - \mu + \frac{\mu}{2} t}{\lambda e^t + (1 - \mu)} e^{x t}
     = \sum_{n \ge 0} \mathfrak{V}_n(x; \lambda; \mu) \frac{t^n}{n!}.
   \]
   When $\lambda = \mu - 1$ and $\mu \ne 2$ (for example $\lambda = 2 > 0$ and
   $\mu = 3 \in \mathbb{R}_+ \setminus \{1\}$), the denominator $\lambda e^t + (1 - \mu)$ vanishes
   at $t = 0$ while the numerator evaluates to $2 - \mu \ne 0$, giving a simple pole at $t = 0$
   rather than a Maclaurin expansion. (When $\lambda = 1$ and $\mu = 2$, the zero of the numerator
   $t$ cancels the simple zero of $e^t - 1$, recovering the classical Bernoulli generating series.)
   Likewise, in Section 5 (`\eqref{EGP18}` and `\eqref{EGP19}`), the term
   $\mathfrak{E}_n\bigl(x; \frac{\lambda}{1 - \mu}\bigr)$ is evaluated at parameter
   $\frac{\lambda}{1 - \mu} = -1$ whenever $\lambda = \mu - 1$ (including $\lambda = 1, \mu = 2$),
   where $\frac{2}{\lambda' e^t + 1}$ has a pole at $t = 0$.
2. **Stated convergence regions around $t = 0$**: In eq. `\eqref{Apostol-Bernoulli}` (line 73),
   the stated region $\lvert t + \ln \lambda \rvert < 2\pi$ contains the pole $t = -\ln \lambda$
   whenever $\lambda \ne 1$ (for instance $\lambda = 2, t = -\ln 2$ gives $\lvert t + \ln 2 \rvert
   = 0 < 2\pi$ and $2 e^t - 1 = 0$). Similarly, in Definition 1 (lines 137–139), for
   $0 \le \mu < 1$ the inequality $\bigl\lvert \ln\bigl(\frac{\lambda}{1 - \mu}\bigr) + z
   \bigr\rvert < 2\pi$ contains the complex poles $z = -\ln\bigl(\frac{\lambda}{1 - \mu}\bigr)
   \pm \pi i$ (e.g., $\lambda = 2, \mu = 0, z = -\ln 2 + \pi i$). Around $t = 0$ for real
   $\lambda > 0, \mu \in \mathbb{R}_+ \setminus \{1\}$, the nearest nonzero poles of
   $\lambda e^z + (1 - \mu) = 0$ lie at distance
   $\sqrt{\bigl(\ln\frac{\lambda}{1 - \mu}\bigr)^2 + \pi^2} \ge \pi$ when $0 \le \mu < 1$ (at
   $z = -\ln(\frac{\lambda}{1 - \mu}) \pm \pi i$, so $\lvert t \rvert < \pi$ suffices for all
   $\lambda > 0$), at distance $2\pi$ when $\lambda = 1, \mu = 2$ (removable singularity at
   $z = 0$, poles at $\pm 2\pi i$), and at distance $\bigl\lvert \ln\bigl(\frac{\lambda}{\mu -
   1}\bigr) \bigr\rvert$ when $\mu > 1$ and $\lambda \ne \mu - 1$.

### Lean counterexamples and amended statements

- Counterexamples (`Papers/arxiv_2102_00137/Errata.lean`):
  - `Papers.arxiv_2102_00137.not_exists_powerSeries_def1_at_two_three`
  - `Papers.arxiv_2102_00137.tendsto_atTop_abs_genFun_at_two_three`
  - `Papers.arxiv_2102_00137.apostolBernoulli_denom_zero_in_paper_disk`
  - `Papers.arxiv_2102_00137.unifiedApostol_denom_zero_in_paper_disk`
- Amended statements:
  - `Papers.arxiv_2102_00137.mul_unifiedApostolNumberSeries`,
    `Papers.arxiv_2102_00137.mul_unifiedApostolPoly`, and
    `Papers.arxiv_2102_00137.hasSum_unifiedApostolFun_of_pos`
    (`Papers/arxiv_2102_00137/BasicAndGenerating.lean`), requiring
    $\lambda \ne \mu - 1 \lor (\lambda = 1 \land \mu = 2)$ and using the pole-free radii around
    $t = 0$
  - `Papers.arxiv_2102_00137.unifiedApostolFun_eq_apostolEulerFun_sub` and
    `Papers.arxiv_2102_00137.unifiedApostolFun_eq_apostolEulerFun_apostolBernoulliFun`
    (`Papers/arxiv_2102_00137/ExplicitAndUpsilon.lean`), requiring $\mu \ne 1$ and
    $\lambda \ne \mu - 1$

---

## 2. Parameter and Coefficient Discrepancy in the Section 5 Third Theorem ($\Upsilon_{n,k}$)

### Source location (`arXiv:2102.00137v1`)

- Section 5, third `theorem` (`ijpa_12_Sep_2020.tex`, lines 276–303)

### Mathematical discrepancy

Lines 277–287 state that for $\mu \ne 1$ and $n \ge 1$,
\[
  (\mu - 1) \sum_{k=1}^n \binom{n}{k} \Upsilon_{n-k, k}\!\left(\frac{x}{2}, \lambda, \mu\right)
  + \left(\frac{\mu}{2} - 1\right) \Delta_{n, 0}\!\left(\frac{x}{2}, \frac{\lambda}{1 - \mu}\right)
  = n(\mu - 2) x^{n-1} - n(n - 1)\mu x^{n-2},
\]
with
\[
  \Upsilon_{n, k}(x, \lambda, \mu) =
  \begin{vmatrix}
    \frac{\lambda}{1 - \mu} \mathfrak{B}_n(x + 1, \lambda) & \mathfrak{V}_k(x; \lambda; \mu) \\
    \mathfrak{B}_n(x, \lambda) & \frac{\lambda}{1 - \mu} \mathfrak{V}_k(x + 1; \lambda; \mu)
  \end{vmatrix}.
\]
Two independent typographical slips occur between this display and its proof (lines 289–303):
1. In the first column of $\Upsilon_{n,k}(x, \lambda, \mu)$, the proof (line 292) expands
   $\Upsilon_{n-k, k}(x, \lambda, \mu)$ into $\Delta_{n-k, k}\bigl(x, \frac{\lambda}{1 - \mu}\bigr)$
   and $\Delta_{n-k, k-1}\bigl(x, \frac{\lambda}{1 - \mu}\bigr)$, which requires the Apostol–Bernoulli
   entries in column 1 of $\Upsilon_{n,k}$ to have parameter $\frac{\lambda}{1 - \mu}$ rather than
   $\lambda$.
2. In line 292 of the proof, substituting `\eqref{EGP18}`
   \[
     \mathfrak{V}_k(x; \lambda; \mu)
     = \frac{1}{2(\mu - 1)}\left[(\mu - 2)\mathfrak{E}_k\!\left(x; \frac{\lambda}{1 - \mu}\right)
       - \frac{\mu k}{2}\mathfrak{E}_{k-1}\!\left(x; \frac{\lambda}{1 - \mu}\right)\right]
   \]
   drops the inner factor $\frac{1}{2}$ on $-\frac{\mu k}{2}$ (writing $-\mu \sum_{k=1}^n k
   \binom{n}{k} \Delta_{n-k, k-1}$ instead of $-\frac{\mu}{2} \sum_{k=1}^n k \binom{n}{k}
   \Delta_{n-k, k-1}$). Restoring this $\frac{1}{2}$ factor yields
   $-\frac{1}{2} n(n - 1)\mu x^{n-2}$ on the right-hand side instead of $-n(n - 1)\mu x^{n-2}$.

At $n = 2$, $\lambda = 2 > 0$, $\mu = 2 \in \mathbb{R}_+ \setminus \{1\}$ ($\lambda \ne \mu - 1$),
and $x = 0$, the paper's printed left-hand side evaluates to $6$, the left-hand side with
column-1 parameter $\frac{\lambda}{1 - \mu}$ evaluates to $-2$, and the paper's printed right-hand
side evaluates to $-4$, whereas the repaired right-hand side
$n(\mu - 2)x^{n-1} - \frac{1}{2} n(n - 1)\mu x^{n-2}$ evaluates to $-2$.

### Lean counterexamples and amended statement

- Counterexamples (`Papers/arxiv_2102_00137/Errata.lean`):
  - `Papers.arxiv_2102_00137.section5_thm3_paper_lhs_at_two_two_zero`
  - `Papers.arxiv_2102_00137.section5_thm3_fixed_lhs_at_two_two_zero`
  - `Papers.arxiv_2102_00137.section5_thm3_counterexample_paper`
  - `Papers.arxiv_2102_00137.section5_thm3_rhs_factor_counterexample`
- Amended statement (`Papers/arxiv_2102_00137/ExplicitAndUpsilon.lean`):
  - `Papers.arxiv_2102_00137.sum_choose_upsilon_add_apostolDet` (using
    `Papers.arxiv_2102_00137.upsilon` with parameter $\frac{\lambda}{1 - \mu}$ in column 1,
    hypothesis $\lambda \ne \mu - 1$, and right-hand side
    $n(\mu - 2)x^{n-1} - \frac{1}{2} n(n - 1)\mu x^{n-2}$)

---

## 3. Binomial Coefficient Index in Section 6 Corollary (``)

### Source location (`arXiv:2102.00137v1`)

- Section 6, Corollary, eq. `\eqref{Int1}` (`ijpa_12_Sep_2020.tex`, lines 324–334)

### Mathematical discrepancy

Equation `\eqref{Int1}` states
\[
  \int_x^{x + y} \mathfrak{V}_n(z; \lambda; \mu)\,\mathrm{d}z
  = \frac{1}{n + 1} \sum_{k=0}^n \binom{n}{k} \mathfrak{V}_k(x; \lambda; \mu) y^{n - (k - 1)}.
\]
As indicated by the proof (lines 332–334), substituting $y \mapsto x + y$ into `\eqref{EGP8}` and
expanding $\mathfrak{V}_{n+1}(x + y; \lambda; \mu) - \mathfrak{V}_{n+1}(x; \lambda; \mu)$ via
`\eqref{EGP4}` at degree $n + 1$ produces binomial coefficients $\binom{n + 1}{k}$ rather than
$\binom{n}{k}$:
\[
  \int_x^{x + y} \mathfrak{V}_n(z; \lambda; \mu)\,\mathrm{d}z
  = \frac{1}{n + 1} \sum_{k=0}^n \binom{n + 1}{k} \mathfrak{V}_k(x; \lambda; \mu) y^{n + 1 - k}.
\]
At $n = 1, \lambda = 1, \mu = 0, x = 0, y = 1$, $\mathfrak{V}_1(z; 1; 0) = E_1(z) = z - \frac{1}{2}$
has $\int_0^1 (z - \frac{1}{2})\,\mathrm{d}z = 0$, whereas
$\frac{1}{2} \sum_{k=0}^1 \binom{1}{k} E_k(0) \cdot 1^{2 - k} = \frac{1}{2}(1 - \frac{1}{2}) =
\frac{1}{4}$.

### Lean counterexample and amended statement

- Counterexample (`Papers/arxiv_2102_00137/Errata.lean`):
  - `Papers.arxiv_2102_00137.section6_cor_int1_counterexample`
- Amended statement (`Papers/arxiv_2102_00137/CalculusAndUmbral.lean`):
  - `Papers.arxiv_2102_00137.integral_unifiedApostolFun_add`

---

## 4. Minor Exposition Notes (Non-Theorem Prose)

- In Section 2 (line 90), the intermediate display for $\lambda^2 T(x + 1, \lambda, t) -
  T(x, \lambda, t)$ writes $\lambda^2 \mathfrak{B}_{n-k}(x, \lambda)\mathfrak{E}_k(x, \lambda)$ in
  the first bracketed term instead of $\lambda^2 \mathfrak{B}_{n-k}(x + 1, \lambda)
  \mathfrak{E}_k(x + 1, \lambda)$; Theorem 1 (``,
  lines 102–113) uses the shifted arguments $x + 1$ and holds for all $\lambda \ne -1$.
- In Section 4 (lines 210 and 227–234), Theorem 3 (``)
  writes "Let $r$ and $m$ be nonnegative integers" where the degree index in the display is $n$,
  and line 227 remarks that Raabe's classical Bernoulli multiplication theorem (line 229, without
  $(-1)^k$) and Euler's odd-$m$ alternating multiplication theorem (line 233) follow from
  Theorem 3 at $\mu = 2$ and $\mu = 0$ respectively. Setting $\mu = 0$ directly yields line 233;
  at $\mu = 2$, Theorem 3 sets $\lambda = 1 - \mu = -1$ (so $\mathfrak{V}_n(\cdot; -1; 2) =
  \mathfrak{B}_n(\cdot; -1)$ rather than $B_n$, with alternating signs $(-1)^k$). Both classical
  Raabe identities (lines 229 and 233) hold and are formalized unconditionally in
  `Papers/arxiv_2102_00137/DeterminantAndRaabe.lean`.
