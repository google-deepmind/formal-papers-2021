# Integral Representations of Ultraspherical Polynomials II (`arXiv:2101.11809v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of N. H. Bingham and Tasmin L. Symons, *"Integral Representations of
Ultraspherical Polynomials II"* (`arXiv:2101.11809v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All statements in this record refer to the compiled source
`intrep_new.tex` (`arXiv:2101.11809v1`).

### 1. Orthogonality Normalization Constant in Section 1 (Eqs. (1.1)–(1.2))

In Section 1 (Introduction), the orthogonality relation for the normalized
ultraspherical polynomials $W_n^\nu$ is displayed as

$$\int_{-1}^1 W_m^\nu(x)\,W_n^\nu(x)\,G_\nu(\mathrm{d}x) = \delta_{mn}\,\omega_n^\nu$$

with $\omega_n^\nu$ in the numerator. Comparing $m = n = 0$ (where $W_0^\nu \equiv 1$ and
$G_\nu$ is a probability measure) and $n \ge 1$ (since $W_n^\nu$ is normalized by $W_n^\nu(1) = 1$,
which satisfies $\omega_n^\nu > 1$ for $n \ge 1, \nu > 0$), the $L^2(G_\nu)$ norm squared of
$W_n^\nu$ is $(\omega_n^\nu)^{-1}$, i.e.,

$$\int_{-1}^1 W_m^\nu(x)\,W_n^\nu(x)\,G_\nu(\mathrm{d}x) = (\omega_n^\nu)^{-1}\,\delta_{m,n}.$$

* **Lean counterexample**: `Papers.arxiv_2101_11809.orthogonality_printed_rhs_counterexample` in
  `Papers/arxiv-2101.11809/Preliminaries.lean` shows that for every $\nu > 0$ at $n = 1$,
  $\int_{-1}^1 W_1^\nu(x)^2\,G_\nu(\mathrm{d}x) = (2\nu + 2)^{-1} \ne 2\nu + 2 = \omega_1^\nu$.
* **Sharp amended statement**: `Papers.arxiv_2101_11809.integral_ultrasphericalW_mul`.

### 2. Poisson Generating Kernel Denominator in Section 2 (Eq. (2.1))

In Section 2 (Preliminaries, Eq. (2.1)), the ultraspherical generating function and Poisson kernel are
printed with denominator $(1 - 2rx + x^2)^{\nu + 1}$ in place of $(1 - 2rx + r^2)^{\nu + 1}$.

* **Lean counterexample**: `Papers.arxiv_2101_11809.poissonKernel_printed_denom_counterexample` in
  `Papers/arxiv-2101.11809/Preliminaries.lean` shows that for every $\nu > 0$ at $r = 1/2$ and
  $x = 0$, $(1 - r^2) / (1 - 2rx + x^2)^{\nu + 1} = 3/4 \ne (3/4) \cdot (5/4)^{-(\nu + 1)} =
  \sum_{n=0}^\infty \omega_n^\nu r^n W_n^\nu(0) W_n^\nu(1)$.
* **Sharp amended statement**: `Papers.arxiv_2101_11809.hasSum_ultraspherical_poissonKernel`.

### 3. Exponent of $(1 - x^2)$ in $H_\nu^\lambda$ in Section 2 (Eq. (2.6))

In Section 2 (Eq. (2.6)), the Sonine Beta-type measure $H_\nu^\lambda$ on $[0, 1]$ is
displayed as

$$H_\nu^\lambda(\mathrm{d}x) := \frac{2\,\Gamma(\lambda + 1/2)}{\Gamma(\nu + 1/2)\,\Gamma(\lambda - \nu)} x^{2\nu}(1 - x^2)^{\lambda - \nu - 1/2}\,\mathrm{d}x$$

with exponent $\lambda - \nu - 1/2$ instead of $\lambda - \nu - 1$ (which appears in the
Feldheim–Vilenkin integral, Eq. (2.10), shortly below). Because $(1 - x^2)^{1/2} < 1$ on
$(0, 1)$, integrating the printed density over $(0, 1)$ yields strictly less than $1$ for every
$0 < \nu < \lambda$.

* **Lean counterexample**: `Papers.arxiv_2101_11809.sonine_printed_exponent_not_prob_counterexample`
  in `Papers/arxiv-2101.11809/Preliminaries.lean` proves that for all $0 < \nu < \lambda$, the
  integral of the printed expression over $(0, 1)$ is not $1$.
* **Sharp amended statement**: `Papers.arxiv_2101_11809.isProbabilityMeasure_sonineMeasure` and
  `Papers.arxiv_2101_11809.eval_ultrasphericalW_eq_feldheim_vilenkin`.

### 4. Bessel Order and Gamma Prefactor in $\Lambda_\mu(t)$ in Section 2 (Eqs. (2.7)–(2.8))

In the display defining $\Lambda_\mu(t)$ (Eq. (2.7)) preceding Eq. (2.8) in Section 2, the expression is
printed as $\Lambda_\mu(t) := \Gamma(\nu + 1)\,J_\nu(t)\,(t/2)^{-\mu}$ (fixing $\nu$ rather than
$\mu$ in the Gamma prefactor and Bessel order), whereas the normalized Bessel function is
$\Lambda_\mu(t) = \Gamma(\mu + 1)\,J_\mu(t)\,(t/2)^{-\mu}$.

* **Lean counterexample**: `Papers.arxiv_2101_11809.besselLambda_printed_order_counterexample` in
  `Papers/arxiv-2101.11809/Preliminaries.lean` verifies that for every $0 < \nu < \lambda$, there
  exists $t > 0$ where $\Lambda_{\lambda - 1/2}(t)$ disagrees with the printed expression at
  $\mu = \lambda - 1/2$.
* **Sharp amended statement**: `Papers.arxiv_2101_11809.sonine_bessel_integral`.

### 5. Endpoint Absolute Continuity in Section 1 (Theorem 1.1)

In Section 1 (Theorem 1.1), the Bingham projection measures $M_\nu^\lambda(x; \mathrm{d}y)$ are
introduced as having densities with respect to $G_\nu(\mathrm{d}y)$ for $x \in [-1, 1]$. At the
boundary points $x = \pm 1$, however, $W_n^\lambda(\pm 1) = (\pm 1)^n$ forces $M_\nu^\lambda(\pm 1;
\cdot) = \delta_{\pm 1}$, which is singular with respect to $G_\nu$ (since $G_\nu(\{\pm 1\}) = 0$).

* **Lean counterexample**:
  `Papers.arxiv_2101_11809.binghamMeasure_endpoint_not_absolutelyContinuous` in
  `Papers/arxiv-2101.11809/SchoenbergClasses.lean` proves that for any $0 < \nu < \lambda$, no
  probability measure supported on $[-1, 1]$ satisfying the projection moment identities at
  $x = 1$ can be absolutely continuous with respect to $G_\nu$.
* **Sharp amended statement**: `Papers.arxiv_2101_11809.binghamMeasure_absolutelyContinuous`
  (restricting to $x \in (-1, 1)$) together with `binghamMeasure_one` and `binghamMeasure_neg_one`.

### 6. Printed Denominator $I$, $r = 1$ Display, and Boundary Endpoints in Section 3 (Theorem 3.1, Eqs. (3.1)–(3.2))

In Section 3 (Theorem 3.1, Eqs. (3.1)–(3.2)), substituting the Feldheim–Vilenkin and Gegenbauer multiplication
integrals into the Abel-regularized Askey–Fitch series (Eq. (2.2)) gives the exact
Poisson-kernel denominator

$$I(r, x, y, u, v) = 1 - 2r\bigl(xy + uv\sqrt{1 - x^2}\sqrt{1 - y^2}\bigr) + r^2(x^2 - x^2 u^2 + u^2).$$

In the printed text of `arXiv:2101.11809v1`, carrying forward the typographical $(1 - 2rx + x^2)^{\nu+1}$
denominator from Section 2 (Eq. (2.1)) produced a different printed $I$ in Eq. (3.2) (with an
$(xy + uv\sqrt{1-x^2}\sqrt{1-y^2})^2 / (x^2 - x^2 u^2 + u^2)$ term in place of
$r^2(x^2 - x^2 u^2 + u^2)$), and the subsequent simplified $r = 1$ display (Eqs. (3.5)–(3.7)) prints
$G_{\nu + 1/2}(\mathrm{d}v)$ and $I^{2(\nu + 1)}$ rather than $G_{\nu - 1/2}(\mathrm{d}v)$ and
$I^{\nu + 1}$. In addition, the final sentence of Theorem 3.1 (*"Moreover, this
holds also for $r = 1$ unless $\nu < \lambda \le \nu + 1$"*) omits the interior hypothesis
$x, y \in (-1, 1)$ from Eq. (2.4): at the endpoint $x = y = 1$, $W_n^\lambda(1) W_n^\nu(1) = 1$,
so $\sum_{n=0}^\infty \omega_n^\nu$ diverges even when $\nu + 1 < \lambda$.

* **Lean counterexamples**:
  `Papers.arxiv_2101_11809.askeyFitch_printed_I_counterexample` and
  `Papers.arxiv_2101_11809.askeyFitch_printed_display_counterexample` in
  `Papers/arxiv-2101.11809/Semigroup.lean`, and
  `Papers.arxiv_2101_11809.askeyFitch_r_one_endpoint_not_summable_counterexample` in
  `Papers/arxiv-2101.11809/AskeyFitchBoundary.lean`.
* **Sharp amended statement**: `Papers.arxiv_2101_11809.askeyFitch_series_eq_double_integral`,
  `Papers.arxiv_2101_11809.hasSum_askeyFitch_series_r_one`, and
  `Papers.arxiv_2101_11809.askeyFitch_series_eq_double_integral_r_one`.

### 7. Dimension-Walk Statement and Right-Continuity Closure in Section 4 (Theorem 4.1)

1. In Section 4, Theorem 4.1 states for $f(x) = \sum_{n=0}^\infty a_n W_n^\nu(x)
   \in \mathcal{P}_\nu$ that $f(x) = \sum_{n=0}^\infty a_n W_n^\lambda(x) \in \mathcal{P}_\lambda$
   (writing $f(x)$ on the left-hand side of the display rather than the dimension-walk integral
   $\int_{-1}^1 f(y)\,M_\nu^\lambda(x; \mathrm{d}y)$ that appears in the proof right below it).
   * **Lean counterexample**: `Papers.arxiv_2101_11809.dimWalks_printed_lhs_counterexample` in
     `Papers/arxiv-2101.11809/SchoenbergClasses.lean` exhibits $\nu = 1/2$, $\lambda = 1$, and
     $f(x) = W_2^{1/2}(x) \in \mathcal{P}_{1/2}$ with $f(0) = -1/2 \ne -1/3 = W_2^1(0)$.
   * **Sharp amended statement**: `Papers.arxiv_2101_11809.hasSum_dimWalkOp` and
     `Papers.arxiv_2101_11809.dimWalkOp_mem_schoenbergClass`.

2. In Section 4, the right-continuity identity for Schoenberg classes is printed without uniform
   closure: $\bigcup \{\mathcal{P}_\mu : \nu < \mu \le \infty\} = \mathcal{P}_\nu$. Because
   $W_2^\nu(x) \in \mathcal{P}_\nu$ has a strictly negative $W_0^\mu$ expansion coefficient
   $(\nu - \mu) / ((2\nu + 1)(\mu + 1)) < 0$ for every $\mu > \nu$ (and negative value at $x = 0$
   excluding $\mathcal{P}_\infty$), the unclosed union is strictly smaller than $\mathcal{P}_\nu$.
   * **Lean counterexample**:
     `Papers.arxiv_2101_11809.schoenbergClass_iUnion_not_eq_without_closure` in
     `Papers/arxiv-2101.11809/SchoenbergClasses.lean`.
   * **Sharp amended statement**:
     `Papers.arxiv_2101_11809.closure_iUnion_schoenbergClass_eq` and
     `Papers.arxiv_2101_11809.closure_iUnion_schoenbergClass_union_infty_eq`.

## Source & Attribution

- **Title**: *Integral Representations of Ultraspherical Polynomials II*
- **Author(s)**: N. H. Bingham, Tasmin L. Symons
- **Copyright**: Copyright © 2021 N. H. Bingham, Tasmin L. Symons (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.11809v1 (`arXiv:2101.11809v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md`
  are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes all theorem-level results in §1–§4 of
`intrep_new.tex` (`arXiv:2101.11809v1`) unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or
unproved conjectures. Section 5 ("Complements") contains expository commentary with no formal
theorems. See `## Formalization Notes` for the seven source discrepancies recorded in the formal
statements and witnessed by Lean counterexamples.

## Section-to-Module Mapping

| Source Section | Mathematical Content | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| §1–§2 | Normalized ultraspherical polynomials $W_n^\nu$, measures $G_\nu$, orthogonality weights $\omega_n^\nu$, Sonine–Bingham measures $H_\nu^\lambda$, Poisson generating kernel, Fourier–Bessel transform $\Lambda_\nu$ | `Papers.arxiv_2101_11809.Preliminaries` | `ultrasphericalW`, `ultrasphericalMeasure`, `ultrasphericalWeight`, `sonineMeasure`, `hasSum_ultraspherical_poissonKernel`, `sonine_bessel_integral` |
| §2–§3 | Gegenbauer's multiplication theorem (Eq. (2.9)), Feldheim–Vilenkin integral (Eq. (2.10)), Abel-regularized Askey–Fitch double-integral theorem (Theorem 3.1, Eqs. (3.1)–(3.2)), §3 counterexamples | `Papers.arxiv_2101_11809.Semigroup` | `ultrasphericalW_mul_eq_integral`, `feldheimQuad`, `eval_ultrasphericalW_eq_feldheim_vilenkin`, `askeyFitchKernel`, `binintDenom`, `askeyFitch_series_eq_double_integral` |
| §1 | Bingham projection kernel densities $m_\nu^\lambda(x, y)$ (for $\nu > 0$ and $\nu = 0$), Chebyshev/Gegenbauer expansions, nonnegativity, integrability, moment identity | `Papers.arxiv_2101_11809.BinghamKernels` | `binghamDensity`, `binghamDensityZero`, `binghamDensity_nonneg_ae`, `integrable_binghamDensity`, `integral_binghamDensity_mul_ultrasphericalW`, `eval_ultrasphericalW_zero_eq_feldheim_vilenkin` |
| §2–§3 | Polynomial weight growth $\omega_n^\nu = O(n^{2\nu})$, Laplace-integral decay $|W_n^\mu(x)| = O(n^{-\mu})$ on $(-1, 1)$, and absolute summability of the $r = 1$ Askey–Fitch series for $\nu + 1 < \lambda$ | `Papers.arxiv_2101_11809.AskeyFitchAsymptotics` | `summable_askeyFitch_series_r_one` |
| §2–§3 | Boundary $r = 1$ convergence of the Askey–Fitch series to $m_\nu^\lambda(x; y)$ for $\nu + 1 < \lambda$, $x, y \in (-1, 1)$, and endpoint divergence witness at $x = y = 1$ | `Papers.arxiv_2101_11809.AskeyFitchBoundary` | `hasSum_askeyFitch_series_r_one`, `askeyFitch_series_eq_double_integral_r_one`, `askeyFitch_r_one_endpoint_not_summable_counterexample` |
| §1, §4 | Borel Bingham projection probability measures $M_\nu^\lambda(x; \mathrm{d}y)$ on $[-1, 1]$, Radon–Nikodym density on $(-1, 1)$, endpoint $\delta_{\pm 1}$ limits, $\lambda \to \infty$ limiting measures $M_\nu^\infty(x; \mathrm{d}y)$ | `Papers.arxiv_2101_11809.BinghamMeasures` | `binghamMeasure`, `isProbabilityMeasure_binghamMeasure`, `eval_ultrasphericalW_eq_integral_binghamMeasure`, `binghamMeasure_absolutelyContinuous`, `binghamMeasureInfty`, `pow_eq_integral_binghamMeasureInfty` |
| §4 | Schoenberg classes $\mathcal{P}_\nu$, $\mathcal{P}_\infty$, Korovkin variance identity, Feller continuity, Chapman–Kolmogorov semigroup identity, dimension-walk operator (Theorem 4.1), monotonicity $\mathcal{P}_\nu \subseteq \mathcal{P}_\mu$ | `Papers.arxiv_2101_11809.DimensionWalks` | `schoenbergClass`, `schoenbergClassInfty`, `integral_sub_sq_binghamMeasure`, `continuousOn_integral_binghamMeasure`, `integral_binghamMeasure_semigroup`, `dimWalkOp`, `hasSum_dimWalkOp`, `dimWalkOp_comp`, `schoenbergClass_antitone` |
| §1, §4 | Inclusion $\mathcal{P}_\infty \subseteq \mathcal{P}_\nu$, uniform-norm closedness of $\mathcal{P}_\nu$ ($\nu > 0$), left and right continuity of $\mathcal{P}_\nu$, §1 and §4 counterexamples | `Papers.arxiv_2101_11809.SchoenbergClasses` | `schoenbergClassInfty_subset`, `isClosed_schoenbergClass`, `iInter_schoenbergClass_eq`, `closure_iUnion_schoenbergClass_eq`, `binghamMeasure_endpoint_not_absolutelyContinuous`, `dimWalks_printed_lhs_counterexample`, `schoenbergClass_iUnion_not_eq_without_closure` |

## Verification

* Build: `lake build`
* Linters & static checks: `lake exe runLinter --no-build`,
  `lake exe module-system Papers.arxiv_2101_11809`,
  `lake exe axioms --module Papers.arxiv_2101_11809`.
