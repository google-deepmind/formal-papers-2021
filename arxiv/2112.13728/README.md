# Three-dimensional Gaussian Fluctuations of Spectra of Overlapping Stochastic Wishart Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of `arXiv:2112.13728v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorem or open-conjecture axioms.

## Formalization Notes

The notes below record the minor typographical and algebraic discrepancies found in the compiled
LaTeX source `Wishart.tex` (`arXiv:2112.13728v1`, after stopping at
`\end{document}` on line 118), together with their amended Lean statements and compiling
verifications in `Papers/arxiv_2112_13728/`.

---

### Item 1: Second-Contour Polynomial Exponent `p_j - 1` vs `p_i - 1` in Theorem 1.1

- **Source location**: `Wishart.tex` (`arXiv:2112.13728v1`),
  Theorem 1.1, lines 56–57.
- **Compiled source display**:
  In both lines of the double-semicircle contour integral for $\mathbb{E}[\xi_i \xi_j]$, the second
  polynomial factor is printed as $(\mu_j + \nu_j + 2 \Re \zeta_j)^{p_i - 1}$ instead of
  $(\mu_j + \nu_j + 2 \Re \zeta_j)^{p_j - 1}$ (and line 54 prints an unclosed superscript
  $X_k^{(p_k}(s_k)$).
- **Consistent formulation in Section 2 & `[DP18]`**:
  In Section 2 (`Wishart.tex` lines 79 and 83–84), the covariance of $X_i^{(k)}$ and $X_j^{(l)}$ is
  written with $(\mu_1 + \nu_1 + 2 \Re \zeta_1)^{k - 1} (\mu_2 + \nu_2 + 2 \Re \zeta_2)^{l - 1}$,
  matching Lemma 2.2 of Dumitriu and Paquette (`[DP18]`, *Random Matrices: Theory and Applications*
  **7**(2), 1850003, 2018), and in Section 3 (`Wishart.tex` line 93) the integration-by-parts
  formula uses $(\mu_i + \nu_i + 2 \Re \zeta_i)^{p_i} (\mu_j + \nu_j + 2 \Re \zeta_j)^{p_j}$.
  Moreover, covariance symmetry $\mathrm{Cov}(\xi_i, \xi_j) = \mathrm{Cov}(\xi_j, \xi_i)$ fails for
  $p_i \neq p_j$ if both exponents are $p_i - 1$.
- **Formalization & compiling verification**:
  `ProbabilityTheory.doubleSemicircleLogKernel` and `ProbabilityTheory.doubleSemicircleErrKernel`
  use `(μ₁ + ν₁ + 2 * (semicircleParam ... φ₁).re) ^ (p₁ - 1)` and
  `(μ₂ + ν₂ + 2 * (semicircleParam ... φ₂).re) ^ (p₂ - 1)`. Symmetry of the resulting limiting
  covariance matrix is verified in `Papers.arxiv_2112_13728.wishartLimCovMatrix_isSymm` and
  `Papers.arxiv_2112_13728.wishartLimCovMatrix_posSemidef`, the mixed-exponent evaluation for
  $(p_1, p_2) = (1, 2)$ and $(2, 1)$ is verified in
  `Papers.arxiv_2112_13728.wishartLimCovEntry_one_two` and
  `Papers.arxiv_2112_13728.wishartLimCovEntry_two_one`, and the explicit non-symmetry counterexample
  for the literal display (`wishartLitContourCovEntry`, giving $\Sigma_{\mathrm{lit}}(0, 1) = 3 \neq 93 =
  \Sigma_{\mathrm{lit}}(1, 0)$ and $3 \neq 681 / 8$ even after squaring $c_1$) is proved in
  `Papers.arxiv_2112_13728.wishartLitContourCovEntry_not_symm`.

---

### Item 2: Entry Cross-Covariance Definition of $c_1(s, t)$ and Cycle Weight $c_1(s, t)^{2 r}$

- **Source location**: `Wishart.tex` (`arXiv:2112.13728v1`),
  Section 1.2 line 39, Theorem 1.1 lines 56–57, Section 2 lines 83–84, and Section 3 lines 93, 97,
  and 101–103.
- **Compiled source display**:
  1. Line 39 defines $c_1(s, t)$ as $\mathbb{E}\lvert Z_{i j}(s) Z_{i j}(t) ]\rvert = c_1(s, t)$
     (with a stray bracket and absolute-value bars, which would make $c_1(s, t) > 0$ even when
     $Z(s)$ and $Z(t)$ are independent, whereas Section 3 line 99 evaluates $c_1(s_i, s_j)$ for a
     real Ornstein–Uhlenbeck process as the bilinear expectation
     $\mathbb{E}[Z_{11}(s_i) Z_{11}(s_j)] = 1 / 2$).
  2. In Theorem 1.1 (lines 56–57) and Section 2 (lines 83–84), $c_1(s_i, s_j)$ is factored linearly
     in front of the logarithmic integral with $\log \lvert (\theta_{i j}^{-1} - \zeta_i \zeta_j) /
     (\theta_{i j}^{-1} - \zeta_i \bar{\zeta}_j) \rvert$ and linearly inside the error coefficient
     $c_2(s_i, s_j) - 1 - 2 \beta^{-1} c_1(s_i, s_j)$.
- **Mathematical derivation on Wishart walks**:
  Each step of a bipartite Wishart walk of length $2 p$ traverses a directed pair of edges
  $Z_{a_t, b_t}(s) \overline{Z_{a_t, b_{t+1}}(s)}$, so each cycle of length $2 r$ ($r \geq 2$) has
  $2 r$ distinct edges. When two closed walks at times $s_i$ and $s_j$ traverse the same simple
  cycle of length $2 r$ once each (the unicyclic walk pairs of Section 2, line 81), each of the
  $2 r$ cycle edges is traversed once at time $s_i$ and once at time $s_j$. With mutually
  independent real/imaginary Dyson coordinates of variance $1 / \beta$ and coordinate
  cross-covariance $\mathbb{E}[Z^{(u)}(s_i) Z^{(u)}(s_j)] = \rho_u(s_i, s_j) / \beta$ (equal to
  $c_1(s_i, s_j) / \beta$ in the isotropic case), the shared $2 r$-cycle expectation of each
  unicyclic walk pair equals $\frac{1}{\beta} \Psi_r(\rho)$ (multiplying by the $2$ cycle
  orientations in asymptotic walk enumeration yields the $\frac{2}{\beta}$ prefactor), where
  $$\Psi_r(\rho) = \frac{1}{\beta} \sum_{u \in \{0, \dots, \beta - 1\}^{2 r}} \chi(u) \prod_{t=1}^{2 r} \rho_{u_t},$$
  which reduces in the isotropic case $\rho_u \equiv c_1$ to $(c_1^2)^r = c_1^{2 r}$ (not $c_1$).
  In particular:
  - At $p_1 = p_2 = 1$: the tree-pair ($r = 1$) contribution has coefficient $c_2 - 1$, so splitting
    off the $m = 1$ harmonic of the logarithmic kernel requires subtracting $2 \beta^{-1} c_1^2$ in
    $K_{\mathrm{err}}(c_2 - 1 - 2 \beta^{-1} c_1^2)$ so that the $2 \beta^{-1} c_1^2$ terms cancel
    to $c_2 - 1$ (note that in line 97 of Section 3, both linear $2 \beta^{-1} c_1$ terms also
    algebraically cancel at $p_1 = p_2 = 1$, masking the missing square for $p = 1$).
  - For independent times $s_i \neq s_j$ where $Z(s_i)$ and $Z(s_j)$ are independent standard
    Gaussians, $c_1 = 0$ and $c_2 = 1$, so $\mathrm{Cov}(X_i^{(p_i)}, X_j^{(p_j)}) = 0$, whereas an
    un-squared factor $c_1$ outside $\log\lvert (\theta^{-1} - \zeta_1 \zeta_2)/(\theta^{-1} -
    \zeta_1 \bar\zeta_2)\rvert$ would fail to scale the $m \geq 2$ harmonics by $(c_1^2)^m$ whenever
    $0 < \lvert c_1 \rvert < 1$. For instance, for real Ornstein–Uhlenbeck entries with
    $c_1 = 1 / 2$ and $c_2 = 1 + 2 c_1^2 = 3 / 2$ on unit-overlap $L \times L$ matrices
    ($\mu_1 = \nu_1 = \mu_2 = \nu_2 = \theta = 1$, $p_1 = p_2 = 2$), exact walk enumeration gives
    limiting covariance $4(c_2 - 1)(1 + 1)^2 + 4 c_1^4 = 8 + 1 / 4 = 33 / 4$, whereas factoring
    $c_1$ linearly gives $32 c_1 + 4 c_1 + 16(c_2 - 1 - 2 c_1) = 18 - 8 = 10$ (which still disagrees
    with the true limit $33 / 4 = 8.25$).
- **Formalization & compiling verification**:
  - `ProbabilityTheory.HasDysonCrossCovariances` models general coordinate-wise cross-covariances
    $\mathbb{E}[Z^{(u)}(s_i) Z^{(v)}(s_j)] = \delta_{u v} \rho_{i j, u} / \beta$ and fourth-moment
    cross-covariances $\mathbb{E}[\lVert Z(s_i)\rVert^2 \lVert Z(s_j)\rVert^2] = c_2(i, j)$.
  - `Papers.arxiv_2112_13728.tendsto_unicyclicPair_centeredWalkMonomial_cov` proves from first
    principles that every shared $2 r$-cycle unicyclic walk pair has asymptotic covariance
    $\Psi_r(\rho_{i j}) / \beta$ (and multiplying by the $2$ cycle orientations in
    `tendsto_card_unicyclicPair_div_pow_of_tendsto_mul` produces the $2 / \beta$ prefactor).
  - `Papers.arxiv_2112_13728.wishartContourCovEntry` places $q = c_1^2$ inside
    `doubleSemicircleLogKernel` ($\log\lvert (\theta^{-1} - c_1^2 \zeta_1 \zeta_2) /
    (\theta^{-1} - c_1^2 \zeta_1 \bar\zeta_2)\rvert$) and $\kappa = c_2 - 1 - 2 \beta^{-1} c_1^2$
    inside `doubleSemicircleErrKernel`, with equivalence proved in
    `Papers.arxiv_2112_13728.wishartLimCovEntry_const_eq_wishartContourCovEntry`.
  - `Papers.arxiv_2112_13728.indepGaussianArray_literal_c1_pos_refutation` constructs two
    independent standard real Gaussian arrays (`c₁ = 0`, `c₂ = 1` for $i \neq j$), proves
    $\mathbb{E}\lvert Z_0(0,0) Z_1(0,0)\rvert = 2 / \pi > 0$ (counterexample to line 39 literally) and
    `wishartLitContourCovEntry 1 1 1 1 1 1 (2 / π) 1 2 2 = 8 / π ≠ 0`.
  - `Papers.arxiv_2112_13728.dysonOU_real_fourth_cross_moment`,
    `Papers.arxiv_2112_13728.wishartLimCovEntry_two_two_example`, and the end-to-end
    `dysonOUArray ℝ` covariance/CLT theorem
    `Papers.arxiv_2112_13728.dysonOU_two_two_cov_and_clt_refutation` verify $\mathbb{E}[Z(s_0)
    Z(s_1)] = 1 / 2$, $\mathbb{E}[Z(s_0)^2 Z(s_1)^2] = 3 / 2$, Wishart trace covariance
    convergence to $681 / 4 = 170.25$, and CLT convergence to `multivariateGaussian 0 Σ` with
    $\Sigma_{0 1} = 681 / 4 \neq 186$.

---

### Item 3: Overall Minus Sign in the Section 3 Full-Circle Integration-by-Parts Display

- **Source location**: `Wishart.tex` (`arXiv:2112.13728v1`),
  Section 3, line 93.
- **Compiled source display**:
  Integrating the main logarithmic term by parts twice over the full circles
  $\lvert \zeta_i \rvert = \sqrt{\mu_i \nu_i}$ and $\lvert \zeta_j \rvert = \sqrt{\mu_j \nu_j}$ is
  printed as
  $$+\frac{c_1(s_i, s_j) \theta_{i j}^{-1}}{2 \beta \pi^2} \oint \oint \frac{(\mu_i + \nu_i + 2 \Re \zeta_i)^{p_i} (\mu_j + \nu_j + 2 \Re \zeta_j)^{p_j}}{(\theta_{i j}^{-1} - \zeta_i \zeta_j)^2} \, d\zeta_i \, d\zeta_j.$$
- **Sign check via Cauchy's residue theorem at $p_i = p_j = 1$**:
  On the positively oriented circle $\lvert z \rvert = r$,
  $\oint (a + 2 \Re z) \, dz = \oint (a + z + r^2 / z) \, dz = 2 \pi i r^2$. Expanding
  $(\theta^{-1} - q z_1 z_2)^{-2} = \theta^2 + 2 q \theta^3 z_1 z_2 + \cdots$, the $m = 0$ product
  is $(2 \pi i r_1^2)(2 \pi i r_2^2) \theta^2 = -4 \pi^2 \theta^2 \mu_1 \nu_1 \mu_2 \nu_2 < 0$
  because $i^2 = -1$. Multiplying by $+\frac{q \theta^{-1}}{2 \beta \pi^2}$ would yield
  $-2 q \beta^{-1} \theta \mu_1 \nu_1 \mu_2 \nu_2 < 0$, the negative of the positive variance term
  $+2 q \beta^{-1} \theta \mu_1 \nu_1 \mu_2 \nu_2$ written two lines later in line 97. Thus the
  correct prefactor carries a minus sign $-\frac{c_1^2 \theta_{i j}^{-1}}{2 \beta \pi^2}$.
- **Formalization & compiling verification**:
  Proved with the exact minus sign in
  `ProbabilityTheory.doubleCircleIntegral_eq_doubleSemicircleLogKernel`,
  `ProbabilityTheory.doubleSemicircleLogKernel_eq_circleIntegral`, and
  `Papers.arxiv_2112_13728.wishartContourCovEntry_eq_circleIntegral`, reconciled with the
  positive closed form $+2 c_1^2 \beta^{-1} \theta \mu_1 \nu_1 \mu_2 \nu_2$ in
  `Papers.arxiv_2112_13728.wishartContourCovEntry_one_one`, and directly refuted for the literal
  `+` display (`litCircleVal = -1 ≠ +1`) in
  `Papers.arxiv_2112_13728.wishartLitCircleIntegral_sign_refutation`.

---

### Item 4: Overlap Parameter $\theta_{i j}$ and Numerical Value in the Section 3 $p_i = p_j = 2$ Example

- **Source location**: `Wishart.tex` (`arXiv:2112.13728v1`),
  Section 3, lines 99–105.
- **Compiled source display**:
  Line 99 sets $(\mu_i, \nu_i, \mu_j, \nu_j, m_{i j}, n_{i j}) = (5, 2, 3, 1, 1, 1)$ with real
  Ornstein–Uhlenbeck entries ($\beta = 1$, $c_1 = 1 / 2$, $c_2 = 3 / 2$), displays lines 101–103,
  and states in line 105 that the formula *"numerically evaluates to $354 - 168 = 186$"* (comparing
  against a 48,000-sample $L = 400$ simulation giving $\approx 181$).
- **Exact algebraic audit**:
  1. For $(\mu_i, \nu_i, \mu_j, \nu_j) = (5, 2, 3, 1)$, if $(m_{i j}, n_{i j}) = (1, 1)$ literally,
     then $\theta_{i j} = \frac{1 \cdot 1}{5 \cdot 2 \cdot 3 \cdot 1} = \frac{1}{30}$ and
     $\theta_{i j} \mu_i \nu_i \mu_j \nu_j = 1$; whereas for top-left submatrices of sizes
     $5 L \times 2 L$ and $3 L \times 1 L$, the overlap is
     $(m_{i j}, n_{i j}) = (\min(5, 3), \min(2, 1)) = (3, 1)$, giving
     $\theta_{i j} = \frac{3 \cdot 1}{30} = \frac{1}{10}$ and
     $\theta_{i j} \mu_i \nu_i \mu_j \nu_j = 3$.
  2. Substituting $\theta_{i j} = 1 / 10$ (so $\theta_{i j} \mu_i \nu_i \mu_j \nu_j = 3$) into the
     paper's un-squared-$c_1$ display (lines 101–103) gives
     $2 \cdot \frac{1}{2} \cdot 3 \cdot (4 \cdot 7 \cdot 4 + 2 \cdot 3) = 3 \cdot 118 = 354$ and
     $(\frac{3}{2} - 1 - 2 \cdot \frac{1}{2}) \cdot 3 \cdot 112 = -\frac{1}{2} \cdot 336 = -168$,
     reproducing $354 - 168 = 186$ identically.
  3. With the true $c_1^{2 r}$ scaling from Item 2 ($c_1^2 = 1 / 4$ for $r = 1$ and $c_1^4 = 1 / 16$
     for $r = 2$), the exact limiting covariance at top-left overlap $\theta_{i j} = 1 / 10$ is
     $$4 (c_2 - 1) \cdot 3 \cdot 7 \cdot 4 + 4 c_1^4 \cdot 3^2 = 168 + \frac{9}{4} = \frac{681}{4} = 170.25$$
     (and at $(m_{i j}, n_{i j}) = (1, 1)$, $\theta_{i j} = 1 / 30$, it equals $225 / 4 = 56.25$).
- **Formalization & compiling verification**:
  All three evaluations ($\theta_{\mathrm{topLeft}} = 1 / 10 \implies 681 / 4$, literal lines
  101–103 at $\theta_{\mathrm{topLeft}} = 1 / 10 \implies 186$, and
  $\theta_{\mathrm{unit}} = 1 / 30 \implies 225 / 4$) are proved in
  `Papers.arxiv_2112_13728.wishartLimCovEntry_two_two_example`, and the end-to-end
  `dysonOUArray ℝ` covariance and CLT limit $681 / 4 \neq 186$ are proved in
  `Papers.arxiv_2112_13728.dysonOU_two_two_cov_and_clt_refutation`.

---

### Item 5: Uniform $2 p_i$-th Entry Moment Hypothesis for Untruncated $\mathrm{Tr}(W_i^{p_i})$ When $p_i \geq 3$

- **Source location**: `Wishart.tex` (`arXiv:2112.13728v1`),
  Section 1.2 lines 35–36 and Theorem 1.1 lines 49–60.
- **Compiled source display**:
  Line 36 states only uniform boundedness of $(4 + \varepsilon)$-th moments
  $\sup_{i, j} \mathbb{E}\lvert Z_{i j}(t)\rvert^{4 + \varepsilon} < \infty$ (with mean $0$,
  variance $1$, and Gaussian fourth moment $1 + 2 / \beta$), while Theorem 1.1 (lines 54–55) centers
  the polynomial trace statistics by the untruncated expectation
  $X_i^{(p_i)}(s_i) = \mathrm{Tr}(W_i(s_i)^{p_i}) - \mathbb{E}\,\mathrm{Tr}(W_i(s_i)^{p_i})$ for
  arbitrary integers $p_i \geq 1$.
- **Why $(4 + \varepsilon)$ moments alone are insufficient for $p_i \geq 3$**:
  Writing $W_i = L^{-1} B_i^* B_i$, expanding $\mathrm{Tr}(W_i^{p_i})$ along the single-edge event
  where every entry of $B_i$ except $(0, 0)$ vanishes leaves $L^{-p_i} \lvert Z_{0 0}(s_i)\rvert^{2 p_i}$,
  whose Lebesgue expectation requires $\mathbb{E}\lvert Z_{0 0}(s_i)\rvert^{2 p_i} < \infty$.
  Whenever $p_i \geq 3$, we have $2 p_i \geq 6$, which exceeds $4 + \varepsilon$ for $\varepsilon \in (0, 2)$.
  Under Mathlib's totalized Bochner integral, a non-integrable random variable returns `0` for
  `∫ ω, wishartTraceStat ... ∂P`, which would silently agree with uncentered `wishartTraceStat` (whose
  mean diverges like $L$).
  Notice that:
  1. For $p_i \in \{1, 2\}$, $2 p_i \leq 4 < 4 + \varepsilon$, so $\mathrm{Tr}(W_i^{p_i})$ is
     automatically integrable from `4 + ε` moments alone; our
     `tendstoInDistribution_wishartTraceVector_of_le_two` and
     `tendstoInDistribution_wishartTraceVector_contour_of_le_two` prove Theorem 1.1 for $p_i \in \{1, 2\}$
     with **zero** extra moment hypotheses.
  2. For arbitrary $p_i \geq 1$, centering by the truncated expectation `recenteredWishartTraceVector`
     requires **only** `4 + ε` moments (`tendstoInDistribution_recenteredWishartTraceVector`), and
     centering by the untruncated expectation `𝔼 Tr(W_i^{p_i})` (`wishartTraceVector`) holds under the
     minimal uniform $2 p_i$-th moment hypothesis `h2p` (`tendstoInDistribution_wishartTraceVector` and
     `tendstoInDistribution_wishartTraceVector_contour`).
- **Formalization & compiling counterexample**:
  `Papers.arxiv_2112_13728.paretoMixArray_satisfies_moments_but_not_integrable_wishartTraceStat`
  constructs the concrete symmetric Pareto(`5`)-Dirac mixture array `paretoMixArray` over `ℝ`
  (`β = 1`, `paretoMixLaw = (2/5) δ_0 + (3/10) Pareto(1, 5) + (3/10) (-Pareto(1, 5))`), proves that it
  satisfies **every** standing Section 1.2 hypothesis (`IsJointDysonEntryArray`, `HasDysonEntryMoments`
  with $\varepsilon = 1 / 2$ and $M = 6$, `HasDysonFourthMoments`, and `HasDysonCrossCovariances`), and
  proves that for **every** $L \geq 1$, $i \in \{0, 1\}$, and $p \geq 3$, the untruncated trace
  $\mathrm{Tr}(W_i(L)^p)$ is **not integrable**:
  `¬ Integrable (fun ω ↦ wishartTraceStat (L : ℝ) (submatrixArray (paretoMixArray i) (topLeftEmb L) (topLeftEmb L) ω) p) paretoMixMeasure`.

## Source & Attribution

- **Title**: *Three-dimensional Gaussian fluctuations of spectra of overlapping stochastic Wishart matrices*
- **Author(s)**: Jeffrey Kuan, Zhengye Zhou
- **Copyright**: Copyright © 2021 Jeffrey Kuan, Zhengye Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.13728 (`arXiv:2112.13728v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled mathematical definitions, main theorems, intermediate
combinatorial/analytic proof steps, remarks, and worked examples in `Wishart.tex`
(`arXiv:2112.13728v1`, lines 1–118 up to `\end{document}`):

1. **Dyson symmetry classes $\beta \in \{1, 2, 4\}$ (`ℝ`, `ℂ`, `ℍ`)**:
   Stated uniformly over any `[DysonDivisionAlgebra 𝔽]` (`ProbabilityTheory.DysonDivisionAlgebra`),
   covering real ($\beta = 1$), complex ($\beta = 2$), and quaternionic ($\beta = 4$) stochastic
   Wishart ensembles simultaneously, with explicit concrete instantiations across all three algebras
   in `dysonOU_real_complex_quaternion_mainTheorem_nonvacuity`.
2. **Entry moment & multi-time cross-covariance hypotheses**:
   Mutually independent entries across $(a, b) \in \mathbb{N} \times \mathbb{N}$ with centered
   unit-variance coordinates, Gaussian-matched fourth moment $\mathbb{E}\lvert Z_{a b}(t)\rvert^4 =
   1 + 2 / \beta$, uniform $(4 + \varepsilon)$-th moments (`HasDysonEntryMoments`), fourth-moment
   cross-covariance $\mathbb{E}[\lvert Z_{a b}(s_i)\rvert^2 \lvert Z_{a b}(s_j)\rvert^2] = c_2(i, j)$,
   and coordinate cross-covariance $\mathbb{E}[Z_{a b}^{(u)}(s_i) Z_{a b}^{(v)}(s_j)] =
   \delta_{u v} \rho_{i j, u} / \beta$ (`HasDysonCrossCovariances`, specializing to isotropic
   $\rho_{i j, u} = c_1(i, j)$ in Theorem 1.1).
3. **Rectangular overlapping Wishart trace statistics & Theorem 1.1**:
   For $1 \leq i \leq k$, rectangular $m_i(L) \times n_i(L)$ submatrices $B_i(s_i)$ extracted via
   arbitrary row/column embeddings `rIdx i L : Fin (m i L) ↪ ℕ` and `cIdx i L : Fin (n i L) ↪ ℕ`,
   forming $W_i(s_i) = \frac{1}{L} B_i(s_i)^* B_i(s_i)$ and centered polynomial trace statistics
   $X_i^{(p_i)}(s_i) = \mathrm{Tr}(W_i(s_i)^{p_i}) - \mathbb{E}\,\mathrm{Tr}(W_i(s_i)^{p_i})$.
   Under $m_i(L)/L \to \mu_i > 0$, $n_i(L)/L \to \nu_i > 0$, and overlap-ratio convergence
   $\frac{m_{i j}(L) n_{i j}(L) L^2}{m_i(L) n_i(L) m_j(L) n_j(L)} \to \theta_{i j}$, we establish:
   - `tendstoInDistribution_wishartTraceVector` &
     `tendstoInDistribution_wishartTraceVector_of_le_two`: convergence in distribution
     (`MeasureTheory.TendstoInDistribution`) to `ProbabilityTheory.multivariateGaussian 0 Σ` on
     `EuclideanSpace ℝ (Fin k)` for arbitrary non-negative overlap limits $\theta_{i j} \geq 0$
     (including $\theta_{i j} = 0$) and anisotropic coordinate cross-covariances $\rho_{i j, u}$.
   - `tendstoInDistribution_wishartTraceVector_contour` &
     `tendstoInDistribution_wishartTraceVector_contour_of_le_two`: Theorem 1.1 in double-semicircle
     contour-integral form (`doubleSemicircleLogKernel` + `doubleSemicircleErrKernel`) for all
     $\theta_{i j} \geq 0$ when $\rho_{i j, u} = c_1(i, j)$.
4. **Full Section 2 combinatorial walk-expansion proof**:
   Bipartite closed-walk expansion, entry truncation at $L^\tau$ ($\tau \in (0, 1/2)$) and $L^1$
   Slutsky transfer, factorization over edge-sharing components, Euler-characteristic classification
   of contributing walk pairs into shared-edge tree pairs and shared-$2 r$-cycle unicyclic pairs,
   exact Narayana-weight asymptotic enumeration, $O(L^{2 \tau - 1})$ vanishing of merged clusters of
   size $\geq 3$, Wick pairing moment convergence via `TauCeti.PerfectMatching`, and multivariate
   Cramér–Wold + univariate Gaussian method of moments.
5. **Section 1.2 Remark & Section 3 full-circle integration by parts and examples**:
   Single-time ($c_1 = 1$) reduction to `[DP18]` Lemma 2.2, Cauchy–Schwarz bound
   $c_2 \leq 1 + 2 / \beta$, double full-circle `circleIntegral` identity via integration by parts,
   closed-form evaluations for $p_1, p_2 \in \{1, 2\}$, stationary Ornstein–Uhlenbeck cross-moments,
   and exact numerical evaluations of both Section 3 benchmarks (see `## Formalization Notes` for five minor
   typographical/algebraic/integrability repairs in `v1`, all verified by compiling counterexamples
   in `ErrataExamples.lean`).

## Module Structure

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2112_13728.lean` | Root barrel re-exporting all formalization modules. |
| `Papers/arxiv_2112_13728/Defs.lean` | Submatrix pools, overlap bounds, Wishart trace vectors, $L^1 \to$ in-measure truncation transfer, and Narayana/contour covariance matrices. |
| `Papers/arxiv_2112_13728/WalkFactorization.lean` | Bipartite closed-walk expansion of centered Wishart traces and expectation factorization over `componentSet`. |
| `Papers/arxiv_2112_13728/ComponentBounds.lean` | Vanishing of components with a multiplicity-$1$ edge and uniform $O(L^{(2\tau - 1) D_C - \lvert V_C\rvert})$ bounds. |
| `Papers/arxiv_2112_13728/TruncatedCrossCov.lean` | Coordinate and norm-squared asymptotic cross-covariances of recentered truncated Dyson arrays. |
| `Papers/arxiv_2112_13728/TreePairExpectations.lean` | Leading-cycle monomial factorization and $(c_2 - 1) + o(1)$ covariance of shared-edge tree pairs. |
| `Papers/arxiv_2112_13728/UnicyclicPairExpectations.lean` | $\Psi_r(\rho) / \beta + o(1)$ covariance of shared-$2 r$-cycle unicyclic walk pairs (yielding $(2 / \beta) \Psi_r(\rho)$ when summed across both cycle orientations). |
| `Papers/arxiv_2112_13728/PairwiseCovariance.lean` | Asymptotic tree-pair and unicyclic-pair counts and pairwise covariance limit `wishartLimCovEntry`. |
| `Papers/arxiv_2112_13728/ClusterVanishing.lean` | Perfect-matching pair partitions, quadratic-form sums, and $O(L^{2\tau - 1})$ vanishing of merged clusters ($\lvert C\rvert \geq 3$). |
| `Papers/arxiv_2112_13728/WickMoments.lean` | Mixed-moment decomposition into perfect-matching pair-clusters plus merged remainder, and pair-cluster product limits. |
| `Papers/arxiv_2112_13728/GaussianCLT.lean` | Symmetry and positive semidefiniteness of `wishartLimCovMatrix`, Wick moment convergence, Cramér–Wold + method-of-moments CLT, and Slutsky transfer. |
| `Papers/arxiv_2112_13728/MainTheorem.lean` | Double-semicircle contour CLT (Theorem 1.1), single-time `[DP18]` remark, and multi-time Ornstein–Uhlenbeck instantiations over `ℝ`, `ℂ`, `ℍ`. |
| `Papers/arxiv_2112_13728/Section3Examples.lean` | Section 3 full-circle `circleIntegral` representation, $p \in \{1, 2\}$ closed forms, and Ornstein–Uhlenbeck numerical benchmarks. |
| `Papers/arxiv_2112_13728/ErrataExamples.lean` | Compiling counterexamples and refutations on canonical carriers for all five items documented in `## Formalization Notes`. |

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 1.2 Moment & Cross-Covariance Setup (`Wishart.tex:33-40`) | `ProbabilityTheory.HasDysonEntryMoments`, `ProbabilityTheory.HasDysonFourthMoments`, `ProbabilityTheory.HasDysonCrossCovariances`, `Papers.arxiv_2112_13728.abs_crossCov_le_one` | Source assumes real/complex/quaternionic ($\beta = 1, 2, 4$) array entries with independent components, $\mathbb{E} Z = 0$, $\mathbb{E}\lvert Z\rvert^2 = 1$, $\mathbb{E}\lvert Z\rvert^4 = 1 + 2/\beta$, $\sup_{a, b} \mathbb{E}\lvert Z_{a b}\rvert^{4+\varepsilon} < \infty$, and two-time cross-moments $c_2(s, t), c_1(s, t)$; Lean models general `[DysonDivisionAlgebra 𝔽]` arrays with uniform $(4+\varepsilon)$-moment bound $M$, $\mathbb{E}\lVert Z\rVert^4 = 1 + 2/\beta$, $\mathbb{E}[\lVert Z(s_i)\rVert^2 \lVert Z(s_j)\rVert^2] = c_2(i, j)$, and bilinear coordinate cross-covariance $\mathbb{E}[Z^{(u)}(s_i) Z^{(v)}(s_j)] = \delta_{u v}\rho_{i j, u}/\beta$ (repairing the stray bracket/bars in line 39). | Defines the entry moment and cross-covariance predicates and proves $\lvert \rho_{i j, u}\rvert \leq 1$ via Cauchy–Schwarz. | `ProbabilityTheory.DysonDivisionAlgebra`, `MeasureTheory.Integrable`, `MeasureTheory.integral` | Genuine Bochner/Lebesgue expectations over `Measure Ω`; instantiated on `dysonOUArray` over `ℝ`, `ℂ`, and `ℍ` in `dysonOUArray_satisfies_clt_hypotheses`. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Section 1.2 Overlapping Submatrices & Centered Wishart Traces (`Wishart.tex:43-47`) | `Papers.arxiv_2112_13728.rowPool`, `Papers.arxiv_2112_13728.colPool`, `Papers.arxiv_2112_13728.wishartTraceVector`, `Papers.arxiv_2112_13728.tendsto_overlap_mul_div_sq`, `Papers.arxiv_2112_13728.overlap_theta_mul_sqrt_le_one` | Source takes $m_i(L) \times n_i(L)$ submatrices $B_i(s_i)$ overlapping in $m_{i j}(L)$ rows and $n_{i j}(L)$ columns with $W_i = B_i^* B_i / L$ and $X_i^{(p)} = \mathrm{Tr}(W_i^p) - \mathbb{E}\,\mathrm{Tr}(W_i^p)$; Lean takes arbitrary row/column embeddings `rIdx i L : Fin (m i L) ↪ ℕ`, `cIdx i L : Fin (n i L) ↪ ℕ`, extracts `submatrixArray`, and forms `(W_i ^ p).trace - ∫ (W_i ^ p).trace` in `EuclideanSpace ℝ (Fin k)`. | Defines `wishartTraceVector`, proves measurability and inner-product expansion, and derives $(m_{i j} n_{i j})/L^2 \to \theta_{i j}\mu_i\nu_i\mu_j\nu_j$ and $\theta_{i j}\sqrt{\mu_i\nu_i}\sqrt{\mu_j\nu_j} \leq 1$. | `ProbabilityTheory.wishartMatrix`, `ProbabilityTheory.centeredWishartTraceStat`, `Matrix.trace`, `EuclideanSpace` | Genuine `Matrix (Fin n) (Fin n) 𝔽` multiplication, conjugate transpose, power, and trace; zero surrogate tuples. | `FAITHFUL` |
| Theorem 1.1 (`Wishart.tex:49-60`) | `Papers.arxiv_2112_13728.tendstoInDistribution_wishartTraceVector_contour`, `Papers.arxiv_2112_13728.tendstoInDistribution_wishartTraceVector_contour_of_le_two`, `Papers.arxiv_2112_13728.tendstoInDistribution_wishartTraceVector`, `Papers.arxiv_2112_13728.tendstoInDistribution_recenteredWishartTraceVector` | Source assumes $m_i/L \to \mu_i > 0$, $n_i/L \to \nu_i > 0$, $m_{i j} n_{i j} L^2 / (m_i n_i m_j n_j) \to \theta_{i j}$, $p_i \geq 1$, and $(4+\varepsilon)$-moment/cross-covariance conditions (allowing $\theta_{i j} = 0$); Lean matches all hypotheses with $\theta_{i j} \geq 0$ (and `tendstoInDistribution_wishartTraceVector` also allows anisotropic $\rho_{i j, u}$), adding uniform $2 p_i$-th entry moments (`h2p`) when $p_i \geq 3$ because untruncated $\mathrm{Tr}(W_i^{p_i})$ fails integrability under $(4+\varepsilon)$ moments alone (see `## Formalization Notes` Item 5; whereas $p_i \in \{1, 2\}$ and truncated-mean centering `recenteredWishartTraceVector` require only $4+\varepsilon$ moments). | Convergence in distribution (`TendstoInDistribution`) of `(X_1^{(p_1)}(s_1), ..., X_k^{(p_k)}(s_k))` to `multivariateGaussian 0 (wishartContourCovMatrix β μ ν θ c₁ c₂ p)` with repaired second-contour exponent $p_j - 1$ and $c_1(s_i, s_j)^2$ inside $K_{\mathrm{log}}$ and $K_{\mathrm{err}}$. | `MeasureTheory.TendstoInDistribution`, `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.doubleSemicircleLogKernel`, `ProbabilityTheory.doubleSemicircleErrKernel` | Every binder inspected; joint intended-domain satisfiability proved across `ℝ`, `ℂ`, and `ℍ` with $\theta_{0 1} = 1/10 \in (0, 1)$, $s = ![0, 1]$, $p = ![1, 2]$ in `dysonOU_real_complex_quaternion_mainTheorem_nonvacuity`; `## Formalization Notes` Items 1, 2 & 5 documented with compiling counterexamples. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Section 1.2 Remark (`Wishart.tex:62`) | `Papers.arxiv_2112_13728.wishartContourCovEntry_singleTime_eq`, `Papers.arxiv_2112_13728.wishartContourCovEntry_singleTime_gaussian_eq`, `Papers.arxiv_2112_13728.c2_le_one_add_two_div_dim`, `Papers.arxiv_2112_13728.c2_sub_one_sub_two_div_dim_nonpos` | Source notes single-time $s_i = s_j$ ($c_1 = 1$) reduces to `[DP18]` Lemma 2.2 and Cauchy–Schwarz gives $c_2(s, t) \leq 1 + 2/\beta$ so the second-line constant is non-positive at $c_1 = 1$. | Proves `wishartContourCovEntry` at $c_1 = 1$ equals `K_log(1) + K_err(c₂ - (1 + 2/β))` (vanishing `K_err` when $c_2 = 1 + 2/\beta$) and proves $c_2(i, j) \leq 1 + 2/\beta$ from $\mathbb{E}[(\lVert Z_i\rVert^2 - \lVert Z_j\rVert^2)^2] \geq 0$. | `Papers.arxiv_2112_13728.wishartContourCovEntry`, `ProbabilityTheory.HasDysonFourthMoments`, `ProbabilityTheory.HasDysonCrossCovariances` | Exact algebraic and $L^2$ Cauchy–Schwarz proof on Dyson arrays; non-vacuously instantiated on `dysonOUArray`. | `FAITHFUL` |
| Section 2 Bipartite Walk Expansion (`Wishart.tex:67-75`) | `Papers.arxiv_2112_13728.wishartTraceStat_submatrixArray_eq_walksOn_sum`, `Papers.arxiv_2112_13728.centeredWishartTraceStat_submatrixArray_eq_walksOn_sum`, `Papers.arxiv_2112_13728.integral_prod_centeredWalkMonomial_eq_prod_componentSet` | Source expands $X_i^{(p)}(t) = L^{-p} \sum_{w \in \mathcal{S}_p} Z_w(t)$ over closed walks of length $2 p$ on $K(R_i, C_i)$; Lean proves both uncentered and centered expansions for arbitrary $p \geq 1$ and arbitrary embeddings `Fin m ↪ ℕ`, `Fin n ↪ ℕ`, plus factorization over maximal edge-sharing components. | Exact pointwise identity $X_i^{(p)}(\omega) = L^{-p} \sum_{w \in \mathrm{walksOn}(R_i, C_i, p)} Z_w(\omega)$ and componentwise product expectation identity. | `ProbabilityTheory.BipartiteClosedWalk`, `Papers.arxiv_2112_13728.walkMonomial`, `Papers.arxiv_2112_13728.centeredWalkMonomial`, `Papers.arxiv_2112_13728.componentSet` | Preserves non-commutative quaternion multiplication order via `dysonRe (List.ofFn ...).prod` rather than commutative scalar shortcuts. | `FAITHFUL` |
| Section 2 Tree-Pair & Unicyclic-Pair Covariance Contributions (`Wishart.tex:77-86`) | `Papers.arxiv_2112_13728.tendsto_treePair_centeredWalkMonomial_cov`, `Papers.arxiv_2112_13728.tendsto_unicyclicPair_centeredWalkMonomial_cov`, `Papers.arxiv_2112_13728.tendsto_card_treePair_div_pow_of_tendsto_mul`, `Papers.arxiv_2112_13728.tendsto_card_unicyclicPair_div_pow_of_tendsto_mul`, `Papers.arxiv_2112_13728.tendsto_integral_mul_recenteredWishartTraceStat` | Source classifies contributing walk pairs on $k + l$ vertices into shared-edge DFS tree pairs and shared-cycle unicyclic pairs and sums their contour contributions; Lean proves individual walk-pair asymptotic covariances $(c_2 - 1) + o(1)$ and $\Psi_r(\rho)/\beta + o(1)$, proves asymptotic pair counts via Narayana walk weights (with factor $2$ from both cycle orientations), bounds all $|V| < k + l$ pairs by $O(L^{2\tau - 1})$, and equates the sum to `wishartContourCovEntry`. | Exact convergence $\mathbb{E}[\widetilde{X}_L(i)\widetilde{X}_L(j)] \to \Sigma_{i j}$ (`wishartLimCovEntry` and `wishartContourCovEntry`, repairing $c_1^{2r}$ vs $c_1$ in lines 83–84). | `ProbabilityTheory.IsTreePair`, `ProbabilityTheory.IsUnicyclicPairAt`, `ProbabilityTheory.narayanaWalkWeight`, `ProbabilityTheory.psiDyson` | Every combinatorial and analytic step proved without external callback hypotheses; `## Formalization Notes` Item 2 documented with compiling counterexamples. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Section 2 Asymptotic Gaussianity via Wick Moments (`Wishart.tex:88`) | `Papers.arxiv_2112_13728.tendsto_mergedCluster_sum_zero`, `Papers.arxiv_2112_13728.integral_prod_recentered_eq_pairs_add_merged`, `Papers.arxiv_2112_13728.tendsto_matchingPairs_sum`, `Papers.arxiv_2112_13728.tendsto_moments_inner_recenteredWishartTraceVector`, `Papers.arxiv_2112_13728.tendstoInMeasure_wishartTraceVector_sub_recentered` | Source invokes `[DP18]` Section 3 cluster/Wick argument for joint Gaussianity; Lean proves complete truncation/recentering transfer, $O(L^{2\tau - 1})$ vanishing of all merged clusters with $\lvert C\rvert \geq 3$, asymptotic pair-cluster factorization indexed by `TauCeti.PerfectMatching`, Gaussian moment identification $(2m-1)!! (t^\top \Sigma t)^m$, and Cramér–Wold + method-of-moments convergence. | Joint convergence of all moments of $\langle \widetilde{X}_L, t\rangle$ to `gaussianReal 0 (t ⬝ᵥ Σ *ᵥ t)` and convergence in distribution of $X_L$ to `multivariateGaussian 0 Σ`. | `TauCeti.PerfectMatching`, `ProbabilityTheory.tendstoInDistribution_gaussianReal_of_moments`, `tendstoInDistribution_iff_tendstoInDistribution_inner`, `MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub` | Zero megatheorems used: the entire `[DP18]` Section 3 cluster/moment CLT argument is proved from first principles under standard Lean axioms. | `FAITHFUL` |
| Section 3 Integration by Parts & Full-Circle Formula (`Wishart.tex:91-95`) | `Papers.arxiv_2112_13728.wishartContourCovEntry_eq_circleIntegral`, `ProbabilityTheory.doubleSemicircleLogKernel_eq_circleIntegral` | Source states double integration by parts rewrites the main logarithmic semicircle integral as a double full-circle contour integral on $\lvert z_1\rvert = \sqrt{\mu_1\nu_1}$, $\lvert z_2\rvert = \sqrt{\mu_2\nu_2}$; Lean proves the identity whenever $\beta \neq 0$, $\mu_1, \nu_1, \mu_2, \nu_2, \theta > 0$, $p_1, p_2 \geq 1$, and $c_1^2 \theta \sqrt{\mu_1\nu_1}\sqrt{\mu_2\nu_2} < 1$ (so the denominator $(\theta^{-1} - c_1^2 z_1 z_2)^2$ has no poles on the torus). | Exact identity equating `wishartContourCovEntry` to $-\frac{c_1^2 \theta^{-1}}{2\beta\pi^2} \Re \oint \oint \frac{(\mu_1+\nu_1+2\Re z_1)^{p_1}(\mu_2+\nu_2+2\Re z_2)^{p_2}}{(\theta^{-1}-c_1^2 z_1 z_2)^2}\,dz_2\,dz_1$ plus the closed-form residue of $K_{\mathrm{err}}$, repairing the missing minus sign and $c_1^2$. | `circleIntegral`, `ProbabilityTheory.doubleSemicircleLogKernel`, `ProbabilityTheory.narayanaWalkWeight` | Genuine Mathlib `∮ z in C(0, r)` contour integrals; sign and $c_1^2$ verified against $p_1 = p_2 = 1$ in `## Formalization Notes` Items 2 & 3. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Section 3 $p_i = p_j = 1$ Closed Form & OU Benchmark (`Wishart.tex:95-99`) | `Papers.arxiv_2112_13728.wishartLimCovEntry_one_one`, `Papers.arxiv_2112_13728.wishartContourCovEntry_one_one`, `Papers.arxiv_2112_13728.dysonOU_real_fourth_cross_moment`, `Papers.arxiv_2112_13728.wishartLimCovEntry_one_one_example` | Source evaluates $p_i = p_j = 1$ and tests real Ornstein–Uhlenbeck entries with $c_1 = 1/2 \implies c_2 = 3/2$ and $(\mu_1, \nu_1, \mu_2, \nu_2, m_{12}, n_{12}) = (4, 2, 1, 1, 1, 1)$ ($\theta = 1/8$). | Proves general $p_1 = p_2 = 1$ formula $(c_2 - 1)\theta\mu_1\nu_1\mu_2\nu_2$, verifies $c_2 = 1 + 2(1/2)^2 = 3/2$ on `dysonOUArray ℝ`, and proves the benchmark covariance equals $1/2$. | `ProbabilityTheory.dysonOUArray`, `Papers.arxiv_2112_13728.wishartLimCovEntry`, `Papers.arxiv_2112_13728.wishartContourCovEntry` | Verified on both `wishartLimCovEntry` and the double contour integral `wishartContourCovEntry`. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Section 3 $p_i = p_j = 2$ Closed Form & OU Benchmark (`Wishart.tex:99-105`) | `Papers.arxiv_2112_13728.wishartLimCovEntry_two_two`, `Papers.arxiv_2112_13728.wishartContourCovEntry_two_two`, `Papers.arxiv_2112_13728.wishartLimCovEntry_two_two_example`, `Papers.arxiv_2112_13728.wishartLimCovEntry_one_two`, `Papers.arxiv_2112_13728.wishartLimCovEntry_two_one` | Source evaluates $p_i = p_j = 2$ at $(\mu_1, \nu_1, \mu_2, \nu_2) = (5, 2, 3, 1)$, real OU ($c_1 = 1/2$, $c_2 = 3/2$), printing $(m_{12}, n_{12}) = (1, 1)$ while evaluating at top-left overlap $(3, 1)$ ($\theta = 1/10$) with un-squared $c_1$ to get $354 - 168 = 186$. | Proves exact $p_1 = p_2 = 2$ closed form $4(c_2 - 1)\theta\mu_1\nu_1(\mu_1+\nu_1)\mu_2\nu_2(\mu_2+\nu_2) + \frac{4}{\beta} c_1^4 \theta^2 \mu_1^2\nu_1^2\mu_2^2\nu_2^2$, proves exact value $681/4 = 170.25$ at $\theta = 1/10$ ($225/4 = 56.25$ at $\theta = 1/30$), and reconciles the literal un-squared $186$ calculation. | `Papers.arxiv_2112_13728.wishartLimCovEntry`, `Papers.arxiv_2112_13728.wishartContourCovEntry`, `ProbabilityTheory.psiDyson` | Both top-left ($\theta = 1/10$) and unit ($\theta = 1/30$) evaluations proved alongside the $186$ diagnostic; see `## Formalization Notes` Item 4. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
