# Approximation of Discontinuous Functions by Kantorovich Exponential Sampling Series

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2102.04398v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing
A. Sathish Kumar, Prashant Kumar, and P. Devaraj, *"Approximation of Discontinuous Functions by
Kantorovich Exponential Sampling Series"* (`arXiv:2102.04398v1`, `Kantorovich_Sampling.tex`) in Lean
4. For each item, both a counterexample satisfying the standing assumptions of the preprint and the
amended theorem are proved in `Papers/arxiv_2102_04398/`.

---

### 1. Space of Uniform Convergence in Theorem 1 (``) and Modulus Decay (Section 3)

- **Compiled source location (`arXiv:2102.04398v1`)**:
  - Section 2, Theorem 1 (``, `Kantorovich_Sampling.tex`, lines 166–170):
    *"Further, if $f \in C(\mathbb{R}^+)$, then $\lim_{w \to \infty} \|f - I_w^\chi f\|_\infty = 0$."*
  - Section 3 (`Kantorovich_Sampling.tex`, lines 385–390): defines $C(\mathbb{R}^+)$ as the space of
    bounded continuous functions on $\mathbb{R}^+$ with $\|f\|_\infty:= \sup_{x \in \mathbb{R}^+}
    |f(x)|$, defines $\omega(f, \delta)$ for $f \in C(\mathbb{R}^+)$, and states property (a):
    $\omega(f, \delta) \to 0$ as $\delta \to 0$.
- **Mathematical note**:
  In the exponential sampling setting (cf. Sathish Kumar and Bajpeyi, *Results Math.* 75:119, 2020,
  cited as `[29]`), global uniform convergence in $\|\cdot\|_\infty$ on $\mathbb{R}^+$ and the
  vanishing of the logarithmic modulus of continuity $\omega(f, \delta)$ as $\delta \to 0^+$ hold
  for bounded *log-uniformly continuous* functions $f \in \mathcal{C}(\mathbb{R}^+)$, rather than
  for all bounded continuous functions $f \in C(\mathbb{R}^+)$. Specifically, for $f(x) = \sin x$,
  $f$ is bounded and continuous on $\mathbb{R}^+$, yet $\omega(\sin, \delta) = 2$ for every
  $\delta > 0$, and for every exponential sampling kernel $\chi$ and every $w > 0$, an integration
  by parts shows $\lim_{x \to \infty} (I_w^\chi \sin)(x) = 0$, yielding
  $\|\sin - I_w^\chi \sin\|_\infty \ge 1$ for all $w > 0$.
- **Lean counterexample**:
  `Papers.arxiv_2102_04398.isBoundedContOnPos_sin`,
  `Papers.arxiv_2102_04398.logModulusOfContinuity_sin`,
  `Papers.arxiv_2102_04398.one_le_supNormPos_sin_sub_kantorovichExpSeries`, and
  `Papers.arxiv_2102_04398.not_tendsto_supNormPos_sin_sub_kantorovichExpSeries`
  (instantiated on concrete kernels via `Papers.arxiv_2102_04398.isExpSamplingKernel_mellinBSpline`
  and `Papers.arxiv_2102_04398.isExpSamplingKernel_chiCont`) in
  `Papers/arxiv_2102_04398/ApproximationAndPrediction.lean`.
- **Amended Lean statements**:
  `Papers.arxiv_2102_04398.tendsto_supNormPos_sub_kantorovichExpSeries` and
  `Papers.arxiv_2102_04398.tendsto_logModulusOfContinuity_nhdsGT_zero_iff` in
  `Papers/arxiv_2102_04398/ApproximationAndPrediction.lean`.

---

### 2. Stationary Point $t = 1$ in Theorems 3, 4, and 5 (``, ``, ``)

- **Compiled source location (`arXiv:2102.04398v1`)**:
  - Section 2, Theorem 3 (``, `Kantorovich_Sampling.tex`, lines 220–230),
  - Section 2, Theorem 4 (``, `Kantorovich_Sampling.tex`, lines 257–259), and
  - Section 2, Theorem 5 (``, `Kantorovich_Sampling.tex`, lines 286–294).
- **Mathematical note**:
  All three statements quantify over an arbitrary jump discontinuity $t \in \mathbb{R}^+$. At the
  point $t = 1 \in \mathbb{R}^+$, however, $\log 1 = 0$, so $w \log 1 = 0 \in \mathbb{Z}$ and
  $t^w = 1$ for every $w > 0$:
  1. In Theorem 4 (``), the shifted second-order Mellin B-spline
     $\chi(x) = \bar{B}_2(e^{-1} x)$ satisfies all kernel conditions, $\psi_\chi^-(u) = 0$ for all
     $u \in (1, e)$, and $\chi(e^{1/2}) = 1/2 \ne 0$. Yet for the unit step signal
     $f = \mathbf{1}_{[1, \infty)}$ at $t = 1$, $(I_w^\chi f)(1) = 0$ for all $w > 0$, so
     $(I_w^\chi f)(1)$ converges pointwise to $0$ as $w \to \infty$. (In the proof of Theorem 4 at
     lines 269–275, the fractional part $w \log t - \lfloor w \log t \rfloor \in (0, 1)$ is also
     denoted by the same symbol $\xi \in (1, e)$ as its exponential, writing $(1 - \xi)^{-1}$ in
     place of $(1 - \log \xi)^{-1}$; the unboundedness contradiction as $\xi \to e^-$ holds via
     $(1 - \log \xi)^{-1}$ whenever $t \ne 1$.)
  2. In Theorem 5 (``), the forward implication `(ii) ⇒ (i)` holds for every
     $t \in \mathbb{R}^+$ including $t = 1$, whereas `(i) ⇒ (ii)` requires $t \ne 1$: adding a
     balanced continuous bump $g(u) - g(e^{-2} u)$ with $\mathrm{supp}\,g \subset (e^{-1}, 1)$ and
     $g(e^{-1/2}) = 1$ to $\chi_c$ produces a continuous compactly supported kernel vanishing on
     $[1, e)$ for which $\lim_{w \to \infty} (I_w^\chi f)(1) = \frac{3}{5} f(1+0) + \frac{2}{5}
     f(1-0)$, while $\psi_\chi^-(e^{1/2}) = \frac{8}{5} \ne \frac{3}{5}$. Likewise, in Theorem 3
     (``), the index set $\{w > 0 : w \log 1 \notin \mathbb{Z}\}$ is empty at $t = 1$.
- **Lean counterexamples**:
  `Papers.arxiv_2102_04398.isExpSamplingKernel_shiftedBSpline2`,
  `Papers.arxiv_2102_04398.psiMinus_shiftedBSpline2_eq_zero_on_Ioo`,
  `Papers.arxiv_2102_04398.exists_mem_Ioo_shiftedBSpline2_ne_zero`,
  `Papers.arxiv_2102_04398.tendsto_kantorovichExpSeries_shiftedBSpline2_unitJumpAtOne_one`,
  `Papers.arxiv_2102_04398.counterexample_theorem3_at_one`,
  `Papers.arxiv_2102_04398.isExpSamplingKernel_chiCounterT5`,
  `Papers.arxiv_2102_04398.continuousOn_chiCounterT5`,
  `Papers.arxiv_2102_04398.chiCounterT5_eq_zero_on_Ico`,
  `Papers.arxiv_2102_04398.tendsto_chiCounterT5_unitJumpAtOne_one`, and
  `Papers.arxiv_2102_04398.not_forall_psiMinus_chiCounterT5_eq` in
  `Papers/arxiv_2102_04398/ExamplesAndBenchmarks.lean`.
- **Amended Lean statements**:
  `Papers.arxiv_2102_04398.tendsto_nonIntLogFilter_iff_psiMinus_eq`,
  `Papers.arxiv_2102_04398.not_exists_tendsto_kantorovichExpSeries_atTop`, and
  `Papers.arxiv_2102_04398.tendsto_atTop_iff_psiMinus_eq_on_Ico` (all with hypothesis `t ≠ 1`),
  together with `Papers.arxiv_2102_04398.tendsto_kantorovichExpSeries_of_psiMinus_eq_const` (valid
  for all $t > 0$) and the $t$-independent Mellin–Fourier equivalences
  `Papers.arxiv_2102_04398.psiMinus_eq_on_Ico_iff_integral_Ioo_eq` and
  `Papers.arxiv_2102_04398.integral_Ioo_eq_iff_integral_Ioi_eq` in
  `Papers/arxiv_2102_04398/JumpDiscontinuity.lean`.

---

### 3. Mellin B-Spline Truncated-Power Exponent (Section 5.1) and Apex Value $\bar{B}_2(1)$ (Section 5.3)

- **Compiled source location (`arXiv:2102.04398v1`)**:
  - Section 5.1 (`Kantorovich_Sampling.tex`, lines 468–474):
    $$\bar{B}_n(x) := \frac{1}{(n-1)!} \sum_{j=0}^n (-1)^j \binom{n}{j}
      \left(\frac{n}{2} + \log x - j\right)_+^{n+1},$$
    together with $\widehat{[\bar{B}_n]_M}(c + i t) = (\frac{\sin(t/2)}{t/2})^n$ ($t \ne 0$).
  - Section 5.3 (`Kantorovich_Sampling.tex`, lines 598–607): displays $\bar{B}_2(x)$ with strict
    branches $1 < x < e$ and $1/e < x < 1$, and $0$ otherwise.
- **Mathematical note**:
  The $n$-th central B-spline has truncated-power degree $n - 1$ rather than $n + 1$ (and its
  purely trigonometric Mellin transform $(\frac{\sin(t/2)}{t/2})^n$ corresponds to the imaginary
  axis $c = 0$). With exponent $n + 1$, for $n = 2$ and $x \ge e$ the alternating sum evaluates to
  $6 \log x \to +\infty$, which is neither compactly supported nor integrable on $\mathbb{R}^+$.
  Likewise, omitting $x = 1$ in the piecewise formula for $\bar{B}_2$ sets $\bar{B}_2(1) = 0$ and
  gives $\sum_{k \in \mathbb{Z}} \bar{B}_2(e^{-k}) = 0 \ne 1$, whereas the continuous tent function
  $\bar{B}_2(x) = \max(0, 1 - |\log x|)$ has $\bar{B}_2(1) = 1$ (matching the exact values
  $I_w^{\chi_c} f(e) = 2.600$ reported in Table 2 for $w \ge 10$).
- **Lean counterexamples**:
  `Papers.arxiv_2102_04398.mellinBSplinePrinted_two_of_exp_le`,
  `Papers.arxiv_2102_04398.tendsto_mellinBSplinePrinted_two_atTop`,
  `Papers.arxiv_2102_04398.not_hasCompactSupport_mellinBSplinePrinted_two`, and
  `Papers.arxiv_2102_04398.not_isExpSamplingKernel_mellinBSplinePrinted_two` in
  `Papers/arxiv_2102_04398/SplineAndKernels.lean`; and
  `Papers.arxiv_2102_04398.tsum_bSpline2StrictPrinted_one` and
  `Papers.arxiv_2102_04398.not_isExpSamplingKernel_bSpline2StrictPrinted` in
  `Papers/arxiv_2102_04398/ExamplesAndBenchmarks.lean`.
- **Amended Lean statements**:
  `Papers.arxiv_2102_04398.mellinBSpline`,
  `Papers.arxiv_2102_04398.hasCompactSupport_mellinBSpline`,
  `Papers.arxiv_2102_04398.isExpSamplingKernel_mellinBSpline`,
  `Papers.arxiv_2102_04398.mellin_mellinBSpline`, and
  `Papers.arxiv_2102_04398.mellinBSpline_two_eq_piecewise` in
  `Papers/arxiv_2102_04398/SplineAndKernels.lean` and
  `Papers/arxiv_2102_04398/ExamplesAndBenchmarks.lean`.

---

### 4. Local Boundedness Hypothesis in the Finite-Moment Branch of Theorem 9 (``)

- **Compiled source location (`arXiv:2102.04398v1`)**:
  Section 5.2, Theorem 9 (``, `Kantorovich_Sampling.tex`, lines 542–572).
- **Mathematical note**:
  Theorem 9 assumes only the exterior asymptotic bounds
  $C_1 |\log u|^{-p} \le \chi(u) \le C_2 |\log u|^{-p}$ for $|\log u| > M$ ($0 < C_1 \le C_2$,
  $1 < p \le 2$, $M > 0$). While the divergence branch $M_\nu(\chi) = +\infty$ for
  $p - 1 \le \nu \le 1$ follows from the exterior lower bound alone, the proof of the finiteness
  branch $0 \le \nu < p - 1$ at line 565 invokes $M_0(\chi) < +\infty$ (which holds whenever $\chi$
  is bounded on the interior interval $[e^{-M}, e^M]$). Without local boundedness on
  $[e^{-M}, e^M]$, the function $\chi(u) = |\log u|^{-p}$ on $(0, \infty) \setminus \{1\}$ with
  $\chi(1) = 0$ satisfies the stated bounds for all $|\log u| > M$ yet has $M_\nu(\chi) = +\infty$
  for every $0 \le \nu < p - 1$ due to the singularity as $u \to 1$.
- **Lean counterexample**:
  `Papers.arxiv_2102_04398.logSingularFunction_bounds` and
  `Papers.arxiv_2102_04398.expAbsMoment_logSingularFunction_eq_top` in
  `Papers/arxiv_2102_04398/SplineAndKernels.lean`.
- **Amended Lean statements**:
  `Papers.arxiv_2102_04398.expAbsMoment_eq_top_of_log_decay` (unconditional divergence branch),
  `Papers.arxiv_2102_04398.expAbsMoment_lt_top_of_log_decay` (under `expAbsMoment 0 χ < ⊤`),
  `Papers.arxiv_2102_04398.expAbsMoment_lt_top_of_log_decay_of_bddOn` (under boundedness on
  $[e^{-M}, e^M]$), and `Papers.arxiv_2102_04398.exists_threshold_of_log_decay` in
  `Papers/arxiv_2102_04398/SplineAndKernels.lean`.

---

### 5. Weight Factor $y^{-c}$ and $X_0$ vs $L^1(\mathbb{R}^+)$ Integrability in Mellin–Jackson Kernels (Section 5.2)

- **Compiled source location (`arXiv:2102.04398v1`)**:
  Section 5.2 (`\subsection{Mellin Jackson kernels}`, `Kantorovich_Sampling.tex`, lines 476–481):
  $$J_{\gamma, \beta}^{-1}(y) := d_{\gamma, \beta}\, y^{-c} \operatorname{sinc}^{2\beta}\left(\frac{\log y}{2\gamma\beta\pi}\right), \qquad d_{\gamma, \beta}^{-1} := \int_0^\infty \operatorname{sinc}^{2\beta}\left(\frac{\log y}{2\gamma\beta\pi}\right)\frac{du}{u},$$
  followed by *"The Mellin Jackson kernels also satisfy the conditions (i), (ii) and (iii) (see `[6]`)."*
- **Mathematical note**:
  In Bardaro, Faina, and Mantellini (*Math. Slovaca* 67(6), 2017, cited as `[6]`), the $y^{-c}$-weighted Mellin–Jackson kernel $J_{\gamma,\beta,c}(y)$ (printed on line 478 with an extraneous exponent $-1$ on $J_{\gamma,\beta}$ and mixed dummy variables $y, u$ in $d_{\gamma,\beta}^{-1}$) is normalized in the weighted Mellin–Lebesgue space $X_c$ ($\int_0^\infty |J_{\gamma,\beta,c}(u)| u^{c-1}\,du = 1$) and satisfies the $X_c$-weighted partition of unity $\sum_{k \in \mathbb{Z}} (e^{-k} u)^c J_{\gamma,\beta,c}(e^{-k} u) = 1$. Relative to the unweighted kernel conditions (i)–(iii) of Section 1.1 (lines 76–82) for $L^\infty(\mathbb{R}^+)$ signals:
  1. When $c \ne 0$, the unweighted partition of unity $\sum_{k \in \mathbb{Z}} \chi(e^{-k} u) = 1$ in condition (ii) does not hold, since $J_{\gamma,\beta,c} \ge 0$ and $J_{\gamma,\beta,c}(e^{\mp 2\gamma\beta\pi (2m + 1/2)\pi}) \to +\infty$ as $m \to \infty$.
  2. Specializing to $c = 0$ gives the unweighted Mellin–Jackson kernel $J_{\gamma,\beta}(y) = d_{\gamma,\beta} \operatorname{sinc}^{2\beta}(\frac{\log y}{2\gamma\beta\pi})$, which belongs to the Haar–Mellin space $X_0$ ($\int_0^\infty J_{\gamma,\beta}(u)\,\frac{du}{u} = 1$), is bounded on $[e^{-1}, e]$, satisfies condition (ii) ($\sum_{k \in \mathbb{Z}} J_{\gamma,\beta}(e^{-k} u) = 1$) and condition (iii) ($M_\nu(J_{\gamma,\beta}) < \infty$ for $0 \le \nu < 2\beta - 1$), is strictly positive on $(1, e)$, and satisfies both pointwise continuity convergence and the integer-log jump characterization of Theorem 2 (``). However, $J_{\gamma,\beta}$ does not belong to unweighted Lebesgue $L^1(\mathbb{R}^+, dy)$ as written in condition (i), because dyadic interval lengths grow exponentially while $(\log y)^{-2\beta}$ decays only logarithmically. Consequently, `IsExpSamplingKernel` fails for every $c \in \mathbb{R}$.
- **Lean counterexamples**:
  `Papers.arxiv_2102_04398.not_forall_hasSum_mellinJacksonWeighted_of_ne_zero`,
  `Papers.arxiv_2102_04398.not_integrableOn_mellinJacksonKernel`,
  `Papers.arxiv_2102_04398.not_isExpSamplingKernel_mellinJacksonKernel`, and
  `Papers.arxiv_2102_04398.not_isExpSamplingKernel_mellinJacksonWeighted` in
  `Papers/arxiv_2102_04398/MellinJackson.lean`.
- **Amended Lean statements**:
  `Papers.arxiv_2102_04398.memMellinSpace_mellinJacksonWeighted`,
  `Papers.arxiv_2102_04398.mellinSpaceNorm_mellinJacksonWeighted`,
  `Papers.arxiv_2102_04398.memMellinSpace_zero_mellinJacksonKernel`,
  `Papers.arxiv_2102_04398.isMellinBandLimited_mellinJacksonWeighted`,
  `Papers.arxiv_2102_04398.hasSum_mellinJacksonKernel`,
  `Papers.arxiv_2102_04398.hasSum_rpow_mul_mellinJacksonWeighted`,
  `Papers.arxiv_2102_04398.expAbsMoment_mellinJacksonKernel_lt_top`,
  `Papers.arxiv_2102_04398.mellinJacksonKernel_pos_of_mem_Ioo`, and
  `Papers.arxiv_2102_04398.tendsto_intLogFilter_mellinJacksonKernel_iff_psiMinus_one_eq` in
  `Papers/arxiv_2102_04398/MellinJackson.lean`.

## Source & Attribution

- **Title**: *Approximation of Discontinuous Functions by Kantorovich Exponential Sampling Series*
- **Author(s)**: A. Sathish Kumar, Prashant Kumar, P. Devaraj
- **Copyright**: Copyright © 2021 A. Sathish Kumar, Prashant Kumar, P. Devaraj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.04398 (`arXiv:2102.04398v1`); arXiv `math.FA` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the results of `arXiv:2102.04398v1` under standard Lean axioms inside
`namespace Papers.arxiv_2102_04398`:

1. **Mellin–Lebesgue Preliminaries, Kernels, and Pointwise Convergence (Section 1 & Theorem 1)**:
   - Weighted Mellin–Lebesgue spaces $X_c$ (`MemMellinSpace`, `mellinSpaceNorm`), Mellin
     band-limited signals (`IsMellinBandLimited`), algebraic and absolute kernel moments
     (`expAlgMoment`, `expAbsMomentAt`, `expAbsMoment`), and exponential sampling kernels
     (`IsExpSamplingKernel`).
   - Moment monotonicity (`expAbsMoment_le_of_le`, `IsExpSamplingKernel.expAbsMoment_zero_lt_top`,
     `IsExpSamplingKernel.exists_sublinear_moment_lt_top`) and the Mellin–Poisson kernel identity
     $\widehat{[\chi]}_M(2 k \pi i) = \delta_{k, 0}$
     (`IsExpSamplingKernel.mellin_two_pi_int_mul_I`).
   - Classical and Kantorovich exponential sampling operators (`expSamplingSeries`,
     `kantorovichExpSeries`) and pointwise convergence $(I_w^\chi f)(t) \to f(t)$ at continuity
     points of bounded measurable signals (`tendsto_kantorovichExpSeries_of_continuousWithinAt`).
2. **Jump-Discontinuity Representation and Convergence Characterizations (Section 2)**:
   - Exact representation formula (``: `kantorovichExpSeries_eq_of_not_int`,
     `kantorovichExpSeries_eq_of_int`) decomposing $(I_w^\chi f)(t)$ via the continuous remainder
     $h_t$ (`jumpRemainder`) and one-sided kernel sums $\psi_\chi^\pm$ (`psiPlus`, `psiMinus`).
   - Characterizations of asymptotic convergence to convex/affine combinations of $f(t+0)$ and
     $f(t-0)$ along integer-log scales $w \log t \in \mathbb{Z}$ (``), non-integer-log
     scales $w \log t \notin \mathbb{Z}$ for $t \ne 1$ (``), pointwise divergence when
     $\chi$ does not vanish identically on $(1, e)$ for $t \ne 1$ (``), full-scale
     convergence and truncated Mellin–Fourier equivalences (``), and convergence at
     removable discontinuities (Remark 1).
3. **Quantitative Degree of Approximation and Causal Linear Prediction (Sections 3 & 4)**:
   - Bounded log-uniformly continuous signals $\mathcal{C}(\mathbb{R}^+)$
     (`IsBoundedLogUniformCont`), logarithmic modulus of continuity $\omega(f, \delta)$
     (`logModulusOfContinuity`), Theorem 6 quantitative H\"older-moment error bound (``:
     `abs_kantorovichExpSeries_sub_le_of_two_le`, `exists_pos_abs_kantorovichExpSeries_sub_le`), and
     global uniform convergence on $\mathcal{C}(\mathbb{R}^+)$
     (`tendsto_supNormPos_sub_kantorovichExpSeries`).
   - Theorem 7 causal truncation of $(I_w^\chi f)(t)$ to past sample intervals when
     $\mathrm{tsupport}\,\chi \subseteq (1, \infty)$ or $(e, \infty)$ (Section 4).
4. **Mellin B-Splines, Mellin–Jackson Kernels, Shifted Combinations, Moment Thresholds, and Benchmarks (Section 5)**:
   - Central Mellin B-splines $\bar{B}_n$ of all orders $n \ge 1$ (`mellinBSpline`), their compact
     support, kernel properties, and imaginary-axis Mellin transform
     $(\frac{\sin(t/2)}{t/2})^n$ (`mellin_mellinBSpline`).
   - Unweighted and $y^{-c}$-weighted Mellin–Jackson kernels (`mellinJacksonKernel`,
     `mellinJacksonWeighted`), their unit norm in $X_c$ and Mellin band-limitedness via B-spline
     Fourier inversion (`memMellinSpace_mellinJacksonWeighted`,
     `isMellinBandLimited_mellinJacksonWeighted`), exponential partition of unity via Poisson
     summation (`hasSum_mellinJacksonKernel`), finite moments $M_\nu < \infty$ for
     $0 \le \nu < 2\beta - 1$, strict positivity on $(1, e)$, and integer-log jump convergence
     (`tendsto_intLogFilter_mellinJacksonKernel_iff_psiMinus_one_eq`).
   - Theorem 8 shifted affine kernel combinations $\chi(u) = (1 - \alpha)\chi_a(u e^{-a-1}) +
     \alpha \chi_b(u e^b)$ (``: `combinedKernel`,
     `tendsto_kantorovichExpSeries_combinedKernel`) and Theorem 9 logarithmic-decay moment dichotomy
     (``: `exists_threshold_of_log_decay`).
   - Concrete piecewise discontinuous test signal $f$ (`exampleSignal`), continuous spline kernel
     $\chi_c$ (`chiCont`), discrete zero-sum perturbation $\theta$ (`thetaPerturb`), discontinuous
     kernel $\chi_d$ (`chiDisc`), and proofs of the exact theoretical jump limits $8/5 = 1.60$,
     $13/5 = 2.60$, and $39/20 = 1.95$ reported in Tables 1, 2, and 3 (the decimal floating-point
     grid evaluations at finite scales $w \in \{1, \dots, 200\}$ in Tables 1–3 and illustrative
     plots in Figures 1–5 are represented via these exact analytical definitions and asymptotic
     limit theorems).

Five statement discrepancies in `arXiv:2102.04398v1` (the space $\mathcal{C}(\mathbb{R}^+)$ vs
$C(\mathbb{R}^+)$ for uniform convergence, the stationary point $t = 1$ where $w \log 1 = 0 \in
\mathbb{Z}$, the B-spline exponent $n - 1$ and apex $\bar{B}_2(1) = 1$, interior boundedness in
Theorem 9, and the $y^{-c}$ weight and $X_0$ vs $L^1(\mathbb{R}^+, dy)$ integrability of
Mellin–Jackson kernels) are documented with Lean counterexamples and amended statements in
`## Formalization Notes`.

## Module Mapping

| Source section (`Kantorovich_Sampling.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2102_04398.lean` | Re-exports all modules below |
| Section 1 & Theorem 1 (part 1) | `Papers/arxiv_2102_04398/Defs.lean` | `MemMellinSpace`, `IsExpSamplingKernel`, `kantorovichExpSeries`, `tendsto_kantorovichExpSeries_of_continuousWithinAt` |
| Section 2 (Lemma 1, Theorems 2–5, Remark 1) | `Papers/arxiv_2102_04398/JumpDiscontinuity.lean` | `kantorovichExpSeries_eq_of_not_int`, `kantorovichExpSeries_eq_of_int`, `tendsto_intLogFilter_iff_psiMinus_one_eq`, `tendsto_nonIntLogFilter_iff_psiMinus_eq`, `not_exists_tendsto_kantorovichExpSeries_atTop`, `tendsto_atTop_iff_psiMinus_eq_on_Ico`, `psiMinus_eq_on_Ico_iff_integral_Ioo_eq` |
| Sections 3 & 4 (Theorems 6–7), Theorem 1 (part 2) | `Papers/arxiv_2102_04398/ApproximationAndPrediction.lean` | `IsBoundedLogUniformCont`, `logModulusOfContinuity`, `abs_kantorovichExpSeries_sub_le_of_two_le`, `tendsto_supNormPos_sub_kantorovichExpSeries`, `kantorovichExpSeries_eq_tsum_lt_of_tsupport_subset_Ioi_one`, `kantorovichExpSeries_eq_tsum_le_floor_sub_one_of_tsupport_subset_Ioi_exp_one` |
| Sections 5.1 & 5.2 (Theorems 8–9) | `Papers/arxiv_2102_04398/SplineAndKernels.lean` | `mellinBSpline`, `isExpSamplingKernel_mellinBSpline`, `mellin_mellinBSpline`, `combinedKernel`, `tendsto_kantorovichExpSeries_combinedKernel`, `expAbsMoment_eq_top_of_log_decay`, `expAbsMoment_lt_top_of_log_decay_of_bddOn` |
| Section 5.2 (Mellin–Jackson kernels) | `Papers/arxiv_2102_04398/MellinJackson.lean` | `mellinJacksonKernel`, `mellinJacksonWeighted`, `memMellinSpace_mellinJacksonWeighted`, `isMellinBandLimited_mellinJacksonWeighted`, `hasSum_mellinJacksonKernel`, `expAbsMoment_mellinJacksonKernel_lt_top`, `tendsto_intLogFilter_mellinJacksonKernel_iff_psiMinus_one_eq`, `not_isExpSamplingKernel_mellinJacksonWeighted` |
| Section 5.3 (Tables 1–3) & Counterexamples | `Papers/arxiv_2102_04398/ExamplesAndBenchmarks.lean` | `exampleSignal`, `chiCont`, `thetaPerturb`, `chiDisc`, `tendsto_chiCont_exampleSignal_exp_neg_one`, `tendsto_chiDisc_exampleSignal_exp_one`, `tendsto_chiDisc_exampleSignal_four` |
