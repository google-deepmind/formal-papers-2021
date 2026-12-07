# Bit Error Rate Analysis for Reconfigurable Intelligent Surfaces with Phase Errors (`arXiv:2101.03162v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bit Error Rate Analysis for Reconfigurable Intelligent Surfaces with Phase Errors*
- **Author(s)**: Imène Trigui, Edouard Komi Agbogla, Mustapha Benjillali, Wessam Ajib, Wei-Ping Zhu
- **Copyright**: Copyright © 2021 Imène Trigui, Edouard Komi Agbogla, Mustapha Benjillali, Wessam Ajib, Wei-Ping Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03162 (`arXiv:2101.03162v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This project formalizes the mathematical definitions, exact density and characteristic-function derivations, Gauss–Chebyshev quadrature convergence, and rigorous high-SNR asymptotic diversity, coding-gain, and quantization-penalty theorems of Trigui, Agbogla, Benjillali, Ajib, and Zhu (`arXiv:2101.03162v1`, `RIS_TWCL.tex`, compiled lines 1–464 up to `\end{document}`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Mathematical scope notes:

- **Direct proof architecture for high-SNR asymptotics**: In Section 4 (`RIS_TWCL.tex` lines 214–285), the source preprint outlines heuristic Mellin–Barnes contour shifts and bivariate/multivariate Fox's $H$-function formulas (Eqs. (17)–(23), (26)) without supplying contour-domination or residue-truncation bounds. Here, every theorem and asymptotic scaling law in Section 4 (small-gain $z(-\ln z)$ PDF asymptotic, large-$s$ Laplace transform asymptotic, $N$-fold positive-half-line convolution asymptotic $y^{2N-1}(-\ln y)^N / \Gamma(2N)$, repaired high-SNR BER integral, 1-bit Erlang/Gamma law, multi-bit BER scaling $\ln(\rho)^N \rho^{-N}$, Proposition 2 diversity orders and coding gains, infinite-resolution limit $L \to \infty$, and quantization penalty) is proved unconditionally and rigorously from first principles via iterated positive convolution and dominated convergence under standard Lean axioms.
- **Discrepancies in printed intermediate/asymptotic formulas**: Ten algebraic, sign, indexing, and prefactor discrepancies in the printed text of `arXiv:2101.03162v1` (in Eqs. (11), (15)–(16), (18)–(20), (24)–(25), (27)–(28), (31)–(32)) are documented in [Formalization Notes](#formalization-notes), proved to differ from the true expressions via Lean counterexamples, and repaired in the main theorems (while the headline diversity orders $N/2$ for $L=2$ and $N$ for $L>2$, and the 1-bit asymptotic BER Eq. (29), hold verbatim).
- **Numerical simulation figures**: Figs. 1 and 2 (`berlis.eps.png` and `berris2.eps.png`) display Monte Carlo BER curves alongside the analytical Gauss–Chebyshev and high-SNR asymptotic curves for $N=5$, $L \in \{2,3,4,\infty\}$ and $N \in \{2,4,6\}$, $L \in \{3,4\}$; Monte Carlo empirical plots are outside the theorem scope, while the underlying $N=5$, $L=2,3$ channel laws and high-SNR asymptotics are instantiated concretely in [`DiversityAnalysis.lean`](Papers/arxiv_2101_03162/DiversityAnalysis.lean).

## Module Map

All declarations live inside `namespace Papers.arxiv_2101_03162` and are exported by [`Papers/arxiv-2101.03162.lean`](Papers/arxiv_2101_03162/):

| Module | Contents |
| :--- | :--- |
| [`SystemModel.lean`](Papers/arxiv_2101_03162/SystemModel.lean) | Unit-second-moment Rayleigh fading (`rayleighUnitMeasure` via `TauCeti.Probability.weibullMeasure 2 1`), uniform phase error (`phaseErrorMeasure`), `IsRISPhaseErrorChannel`, `canonicalRISMeasure` witness, baseband signal reduction (Eqs. (1)–(4)), `avgBER`, and BPSK error-probability equivalence |
| [`IntegralIdentities.lean`](Papers/arxiv_2101_03162/IntegralIdentities.lean) | Craig's integral representation of `erfc` and `erf` (Eq. (13)), and the bilateral Gaussian-reciprocal integral |
| [`ProductDensity.lean`](Papers/arxiv_2101_03162/ProductDensity.lean) | Phase cosine PDF `phaseCosinePDF` (Eq. (9)), pushforward law `hasPDF_cos_uniformMeasure`, Rayleigh-phase product PDF `rayleighPhaseProductPDF` (Eqs. (11)–(12)), and Tonelli product-density pipeline |
| [`ElementPDF.lean`](Papers/arxiv_2101_03162/ElementPDF.lean) | Proposition 1 (`elementGainPDF`, Eq. (8)) via convolution identity (Eq. (10)), normalization and exponential tail bound, Remark 1 (`oneBitElementGainPDF`, Eq. (14), `Exp(2)` law), and $L \to 2^+$ limit |
| [`CharacteristicFunction.lean`](Papers/arxiv_2101_03162/CharacteristicFunction.lean) | Repaired single-element CHF `elementGainCHF` (Eq. (15)), $O(\lvert t\rvert^{-1})$ decay bound, sign-discrepancy theorems for `literalEq15ElementGainCHF`, and combined $\sqrt{\gamma}$ CHF product factorization (Eq. (7)) |
| [`CharacteristicBER.lean`](Papers/arxiv_2101_03162/CharacteristicBER.lean) | Confluent hypergeometric Fourier kernel `chfBERKernel` (Eq. (6), via `Complex.kummerM`), $O((1+\lvert t\rvert)^{-1})$ bound, and exact CHF BER integral (Eq. (5)) |
| [`GaussChebyshevCHF.lean`](Papers/arxiv_2101_03162/GaussChebyshevCHF.lean) | $n$-point Gauss–Chebyshev quadrature `gcqElementGainCHF` and `gcqAvgBER` (Eq. (16)), uniform decay, $n \to \infty$ convergence to `avgBER`, $k=0$ and sign erratum analysis, and fixed-$n$ high-$t$ relative-error divergence |
| [`SmallGainAsymptotics.lean`](Papers/arxiv_2101_03162/SmallGainAsymptotics.lean) | Strict positivity of `elementGainPDF`, uniform $O(z)$ approximation, repaired small-argument $z(-\ln z)$ asymptotic (Eq. (18)), exact Laplace transform, and repaired large-$s$ asymptotics (Eqs. (19)–(20)) |
| [`ConvolutionAsymptotics.lean`](Papers/arxiv_2101_03162/ConvolutionAsymptotics.lean) | $N$-fold positive-half-line convolution `iterPositiveConv`, probability pushforward law for sums of i.i.d. positive RVs, Gamma exponential tail bound, and inductive $y^{2N-1}(-\ln y)^N / \Gamma(2N)$ asymptotic |
| [`HighSNRIntegrals.lean`](Papers/arxiv_2101_03162/HighSNRIntegrals.lean) | Mellin transform of `erfc`, parametric high-SNR Laplace–`erfc` asymptotic engine, `repairedPe3Integral` and $\tan\pi = 0$ collapse of `literalPe3Integral` (Eq. (25)), 1-bit `gammaMeasure N 2` law, normalized SNR PDF (Eq. (28)), and 1-bit BER asymptotic (Eq. (29)) |
| [`DiversityAnalysis.lean`](Papers/arxiv_2101_03162/DiversityAnalysis.lean) | Multi-bit combined-amplitude and $\sqrt{\gamma}$ PDFs (Eq. (24)), multi-bit high-SNR BER asymptotic (Eq. (27)), Proposition 2 diversity orders (Eq. (30)) and coding gains (Eq. (31)), $L \to \infty$ limit, quantization penalty (Eq. (32)), and concrete $N=5$ channel witnesses |

## Source Correspondence

| Source Reference (`RIS_TWCL.tex`, `arXiv:2101.03162v1`) | Lean Declarations |
| :--- | :--- |
| Section 2, Eqs. (1)–(4): received signal, phase error, SNR | `receivedSignal`, `phaseError`, `receivedSignal_re_eq`, `receivedSignal_re_eq_combinedAmplitude`, `instSNR`, `sqrtSNR`, `avgBER`, `bpskErrorProb_eq_avgBER`, `receivedSignal_bpskErrorProb_eq_avgBER` |
| Section 3, Eqs. (5)–(7): CHF BER & $\phi_x(t)$ factorization | `chfBERKernel`, `avgBER_eq_charFun_integral`, `combinedAmplitude_charFun_eq_prod`, `sqrtSNR_charFun_eq_prod`, `sqrtSNR_charFun_eq_pow_elementGainCHF` |
| Section 3, Proposition 1 & Eqs. (8)–(13): $f_{z_i}(z)$ | `elementGainPDF`, `phaseCosinePDF`, `rayleighPhaseProductPDF`, `rayleighPhaseProductPDF_eq_integral` (repaired), `erf_eq_one_sub_craig_integral`, `elementGainPDF_eq_convolution`, `proposition1_hasPDF_elementGain`, `proposition1_hasPDF_channel_elementGain` |
| Section 3, Remark 1 & Eq. (14): 1-bit $f_{z_i}(z) = 2\mathrm{e}^{-2z}$ | `oneBitElementGainPDF`, `remark1_oneBit_hasPDF_elementGain`, `remark1_oneBit_hasLaw_expMeasure`, `remark1_oneBit_channel_hasLaw_expMeasure`, `tendsto_elementGainPDF_nhdsGT_two` |
| Section 3, Eqs. (15)–(16): $\phi_{z_i}(t)$ & GCQ | `elementGainCHF`, `charFun_elementGain_eq_elementGainCHF`, `gcqElementGainCHF`, `gcqAvgBER`, `tendsto_gcqElementGainCHF_atTop`, `tendsto_gcqAvgBER_atTop` |
| Section 4, Eqs. (18)–(20): small-$z$ PDF & large-$s$ Laplace | `asympCoeff`, `tendsto_elementGainPDF_div_nhdsGT_zero` (repaired), `elementGainLaplace`, `tendsto_elementGainLaplace_mul_div_log_atTop` (repaired), `sqrtSNRLaplace_eq_pow`, `tendsto_sqrtSNRLaplace_atTop` (repaired) |
| Section 4, Eqs. (24)–(25), (27): small-SNR PDF & BER scaling ($L>2$) | `iterPositiveConv`, `combinedAmplitudePDF`, `sqrtSNRPDF`, `tendsto_sqrtSNRPDF_div_nhdsGT_zero` (repaired), `repairedPe3Integral` (repaired), `asympBER_multiBit`, `tendsto_multiBit_avgBER_div_asympBER_multiBit` (repaired) |
| Section 4, Eqs. (28)–(29): 1-bit ($L=2$) SNR PDF & BER | `hasLaw_oneBit_combinedAmplitude_gammaMeasure`, `oneBitCombinedAmplitudeLaplace`, `oneBitNormalizedSNRPDF`, `hasLaw_oneBit_normalizedSNR`, `asympBER_oneBit`, `tendsto_oneBit_avgBER_div_asympBER_oneBit` |
| Section 4, Proposition 2 & Eq. (30)–(32): diversity, coding gain, penalty | `diversityOrder`, `proposition2_diversityOrder_oneBit`, `proposition2_diversityOrder_multiBit`, `proposition2_diversityOrder`, `codingGain`, `proposition2_codingGain_asymptotic` (repaired), `asympBER_infiniteRes`, `tendsto_asympBER_multiBit_atTop_L`, `quantizationPenalty`, `tendsto_canonicalRIS_logb_avgBER_ratio` (repaired) |

## Formalization Notes

This section records mathematical discrepancies found in the compiled LaTeX source `RIS_TWCL.tex` of `arXiv:2101.03162v1` (*Bit Error Rate Analysis for Reconfigurable Intelligent Surfaces with Phase Errors* by Imène Trigui, Edouard Komi Agbogla, Mustapha Benjillali, Wessam Ajib, and Wei-Ping Zhu), together with compiling Lean counterexamples and repaired statements proved under standard Lean axioms inside `namespace Papers.arxiv_2101_03162`.

(Note on equation numbering: in `RIS_TWCL.tex`, `align`/`eqnarray` environments with `\nonumber` increment the LaTeX equation counter once per numbered row, yielding compiled equation numbers (1)–(32) for `RIS_TWCL.tex` lines 81–345; all equation numbers and line numbers below refer directly to the compiled source `RIS_TWCL.tex`.)

### 1. Missing Factor $x$ in the Product Density Integral (`RIS_TWCL.tex` line 162, Eq. (11))

* **Printed statement**: Under independent $g_i \sim \mathrm{Rayleigh}$ ($f_{g_i}(y) = 2y\mathrm{e}^{-y^2}$) and $v_i = \cos(\theta_i^{\mathcal{E}})$ with $\theta_i^{\mathcal{E}} \sim \mathrm{Unif}[-\pi/L, \pi/L]$, the source prints
  $$f_{g_i v_i}(x) = \frac{2L}{\pi} \int_{\cos(\pi/L)}^{1} \frac{\mathrm{e}^{-x^2/z^2}}{z^2\sqrt{1 - z^2}}\,\mathrm{d}z.$$
* **Discrepancy**: Evaluating $\int_0^1 \frac{1}{z} f_{g_i}(x/z) f_{v_i}(z)\,\mathrm{d}z$ yields an extra factor of $x$ in front of the integral. Without $x$, the integral evaluates to $f_{g_i v_i}(x) / x$ rather than Eq. (12) (line 167).
* **Lean counterexample & repair** ([`ProductDensity.lean`](Papers/arxiv_2101_03162/ProductDensity.lean)):
  * [`literal_eq11_ne_rayleighPhaseProductPDF`](Papers/arxiv_2101_03162/ProductDensity.lean#L565-L591) proves that for every $L > 2$ and every $x > 0$ with $x \neq 1$, the printed integral without $x$ is strictly unequal to `rayleighPhaseProductPDF L x`.
  * [`rayleighPhaseProductPDF_eq_integral`](Papers/arxiv_2101_03162/ProductDensity.lean#L471-L560) and [`integral_mul_cos_weibull_uniform`](Papers/arxiv_2101_03162/ProductDensity.lean#L931-L943) prove the exact integral identity with prefactor `2 * L * x / Real.pi` and identify the law of $g_i \cos(\theta_i^{\mathcal{E}})$ with `rayleighPhaseProductPDF L`.

### 2. Sign Reversal in the Single-Element Characteristic Function (`RIS_TWCL.tex` lines 188–192, Eq. (15))

* **Printed statement**: Using $\phi_{z_i}(t) = \int_0^\infty f_{z_i}(z)\mathrm{e}^{jtz}\,\mathrm{d}z$, the source prints $(j t + 2)^{-1}$ and $(j t + 2\sqrt{1 + \tan^2(\pi/L)/\sin^2\psi})^{-1}$ in the denominators of $\phi_{z_i}(t)$.
* **Discrepancy**: For any $a > 0$, $\int_0^\infty \mathrm{e}^{-az + \mathrm{i}tz}\,\mathrm{d}z = (a - \mathrm{i}t)^{-1}$, whereas $(a + \mathrm{i}t)^{-1} = \overline{(a - \mathrm{i}t)^{-1}}$ is the complex conjugate (corresponding to $\mathbb{E}[\mathrm{e}^{-\mathrm{i}tz_i}]$). In particular, the printed expression has strictly negative imaginary part for $L > 2$ and $t > 0$, whereas $\mathbb{E}[\mathrm{e}^{\mathrm{i}tz_i}]$ has strictly positive imaginary part since $z_i > 0$ almost surely.
* **Lean counterexample & repair** ([`CharacteristicFunction.lean`](Papers/arxiv_2101_03162/CharacteristicFunction.lean)):
  * [`literalEq15ElementGainCHF_eq_star`](Papers/arxiv_2101_03162/CharacteristicFunction.lean#L654-L661) and [`literalEq15_ne_elementGainCHF`](Papers/arxiv_2101_03162/CharacteristicFunction.lean#L664-L670) prove that `literalEq15ElementGainCHF L t = star (elementGainCHF L t)` and differs strictly from `elementGainCHF L t` for all $L > 2$ and $t > 0$.
  * [`charFun_elementGain_eq_elementGainCHF`](Papers/arxiv_2101_03162/CharacteristicFunction.lean#L239-L354) and [`im_elementGainCHF_pos`](Papers/arxiv_2101_03162/CharacteristicFunction.lean#L474-L559) prove the exact repaired CHF using `2 - I * t` and `(elemRate L ψ - I * t)⁻¹`.

### 3. Lower Summation Index $k = 0$ and Sign Error in Gauss–Chebyshev Quadrature (`RIS_TWCL.tex` lines 195–198, Eq. (16))

* **Printed statement**: For the $n$-point Gauss–Chebyshev approximation of $\phi_{z_i}(t)$, the source writes
  $$\sum_{k=0}^{n} \frac{\sqrt{1 - a_k^2}}{j t + 2\sqrt{1 + \frac{\tan(\pi/L)^2}{\sin(\frac{\pi}{4}(a_k+1))^2}}}, \quad a_k = \cos\!\left(\frac{\pi}{2n}(2k-1)\right).$$
* **Discrepancy**: Standard $n$-point Gauss–Chebyshev quadrature of the first kind sums over $k = 1, \dots, n$, not $k = 0, \dots, n$. Including $k = 0$ duplicates the $k = 1$ node ($a_0 = \cos(-\pi/(2n)) = \cos(\pi/(2n)) = a_1$) and introduces an $O(n^{-2})$ bias at finite $n$ (in addition to the $+ j t$ conjugation error from Item 2 above). Moreover, for any fixed $n \ge 1$, the truncated GCQ sum has a nonzero leading coefficient as $|t| \to \infty$ whereas $\phi_{z_i}(t) = o(|t|^{-1})$, so the pointwise relative error diverges as $|t| \to \infty$ (while the integrated BER error converges to $0$ as $n \to \infty$).
* **Lean counterexample & repair** ([`GaussChebyshevCHF.lean`](Papers/arxiv_2101_03162/GaussChebyshevCHF.lean)):
  * [`gcqNode_zero_eq_one`](Papers/arxiv_2101_03162/GaussChebyshevCHF.lean#L239-L240) shows $a_0 = a_1$; [`star_literalEq16GCQ_zero_ne`](Papers/arxiv_2101_03162/GaussChebyshevCHF.lean#L561-L578) proves strict inequality at $t = 0$ for all $L > 2$ and $n \ge 1$; [`tendsto_literalEq16GCQ_atTop`](Papers/arxiv_2101_03162/GaussChebyshevCHF.lean#L582-L605) and [`literalEq16GCQ_limit_ne_elementGainCHF`](Papers/arxiv_2101_03162/GaussChebyshevCHF.lean#L608-L611) show that the $n \to \infty$ limit of `literalEq16GCQ` equals `star (elementGainCHF L t) ≠ elementGainCHF L t` for $t > 0$.
  * [`tendsto_gcqElementGainCHF_atTop`](Papers/arxiv_2101_03162/GaussChebyshevCHF.lean#L312-L417) and [`tendsto_gcqAvgBER_atTop`](Papers/arxiv_2101_03162/GaussChebyshevCHF.lean#L497-L516) prove quadrature convergence of the repaired $k = 1, \dots, n$ sum `gcqElementGainCHF` and `gcqAvgBER` to `elementGainCHF` and `avgBER`; [`tendsto_gcq_relError_atTop`](Papers/arxiv_2101_03162/GaussChebyshevCHF.lean#L713-L743) documents the fixed-$n$, $t \to \infty$ relative-error divergence.

### 4. Sign Error in the Small-Gain PDF Expansion (`RIS_TWCL.tex` line 226, Eq. (18b))

* **Printed statement**: As $z \to 0^+$, the source writes
  $$f_{z_i}(z) \underset{z\rightarrow 0}{\approx} \frac{4L}{\pi} z \ln\!\left(z\tan\left(\frac{\pi}{L}\right)\right)\tan\left(\frac{\pi}{L}\right).$$
* **Discrepancy**: For $0 < z < \cot(\pi/L)$, $\ln(z\tan(\pi/L)) < 0$, making the printed expression strictly negative, whereas $f_{z_i}(z) > 0$ for all $z > 0$ and $L > 2$. The missing minus sign arises from taking the residue sign of $-\ln(z \tan(\pi/L))$ with the opposite sign; the true leading asymptotic as $z \to 0^+$ is $(4 L \tan(\pi/L) / \pi) z (-\ln z)$.
* **Lean counterexample & repair** ([`SmallGainAsymptotics.lean`](Papers/arxiv_2101_03162/SmallGainAsymptotics.lean)):
  * [`literalEq18b_neg`](Papers/arxiv_2101_03162/SmallGainAsymptotics.lean#L730-L738) proves `literalEq18b L z < 0` for $L > 2$ and $0 < z < \cot(\pi/L)$ (while [`elementGainPDF_pos`](Papers/arxiv_2101_03162/SmallGainAsymptotics.lean#L166-L212) proves `0 < elementGainPDF L z`), and [`tendsto_elementGainPDF_div_literalEq18b`](Papers/arxiv_2101_03162/SmallGainAsymptotics.lean#L741-L789) proves `elementGainPDF L z / literalEq18b L z → -1` as $z \to 0^+$.
  * [`tendsto_elementGainPDF_div_nhdsGT_zero`](Papers/arxiv_2101_03162/SmallGainAsymptotics.lean#L647-L679) proves `elementGainPDF L z / (asympCoeff L * z * (-Real.log z)) → 1` as $z \to 0^+$.

### 5. Missing Factor of $2$ in the Large-$s$ Laplace Transform (`RIS_TWCL.tex` lines 233 and 237, Eqs. (19)–(20))

* **Printed statement**: The source writes
  $$\mathcal{L}_{z_i}(s) = \frac{2L\tan(\pi/L)}{\pi}\frac{\ln s}{s^2}, \qquad \mathcal{L}_x(s) = \left(\frac{2L\tan(\pi/L)}{\pi}\frac{\ln(\sqrt{\rho}s)}{\rho s^2}\right)^N.$$
* **Discrepancy**: Integrating $\int_0^\infty (4 L \tan(\pi/L)/\pi) z(-\ln z)\mathrm{e}^{-sz}\,\mathrm{d}z$ yields leading term $(4 L \tan(\pi/L)/\pi)(\ln s / s^2)$, since $\int_0^\infty u\mathrm{e}^{-u}\,\mathrm{d}u = 1$. The printed prefactor $2 L \tan(\pi/L)/\pi$ is smaller by a factor of $2$ (which propagates as $2^N$ into $\mathcal{L}_x(s)$).
* **Lean counterexample & repair** ([`SmallGainAsymptotics.lean`](Papers/arxiv_2101_03162/SmallGainAsymptotics.lean)):
  * [`tendsto_elementGainLaplace_div_literalEq19`](Papers/arxiv_2101_03162/SmallGainAsymptotics.lean#L1335-L1347) proves `elementGainLaplace L s / literalEq19 L s → 2` as $s \to \infty$, and [`tendsto_sqrtSNRLaplace_div_literalEq20`](Papers/arxiv_2101_03162/SmallGainAsymptotics.lean#L1432-L1461) proves that the ratio of $\mathbb{E}[\mathrm{e}^{-s\sqrt{\gamma}}]$ to `literalEq20 L ρ N s` converges to $2^N$ as $s \to \infty$.
  * [`tendsto_elementGainLaplace_mul_div_log_atTop`](Papers/arxiv_2101_03162/SmallGainAsymptotics.lean#L952-L1321) and [`tendsto_sqrtSNRLaplace_atTop`](Papers/arxiv_2101_03162/SmallGainAsymptotics.lean#L1389-L1415) prove the exact large-$s$ asymptotics with `asympCoeff L = 4 * L * Real.tan (Real.pi / L) / Real.pi`.

### 6. Sign and Factor-$(-2)^N$ Error in the Small-SNR PDF Expansion (`RIS_TWCL.tex` line 263, Eq. (24))

* **Printed statement**: As $x \to 0^+$, the source prints
  $$f_x(x) \underset{x\rightarrow 0}{\approx} \left(\frac{2L\tan(\pi/L)}{\rho\pi}\right)^N \frac{x^{2N-1}\ln(\rho x)^N}{\Gamma(2N)}.$$
* **Discrepancy**: Substituting $z = x / \sqrt{\rho}$ into the $N$-fold convolution asymptotic of $f_{z_i}$ yields $(4 L \tan(\pi/L) / (\rho \pi))^N x^{2N-1} (-\ln(x / \sqrt{\rho}))^N / \Gamma(2N)$. In the printed formula: (a) the missing factor of $2$ per RIS element contributes $2^N$; and (b) $\ln(\rho x)^N$ has the wrong sign (and is strictly negative for odd $N$ and $0 < x < \rho^{-1}$), contributing $(-1)^N$. Together, the ratio of the true density to the printed formula tends to $(-2)^N \neq 1$ as $x \to 0^+$.
* **Lean counterexample & repair** ([`DiversityAnalysis.lean`](Papers/arxiv_2101_03162/DiversityAnalysis.lean)):
  * [`literalSqrtSNRPDF_neg_of_odd`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L211-L219) proves `literalSqrtSNRPDF L ρ N x < 0` for odd $N$, $L > 2$, $\rho > 0$, $0 < x < \rho^{-1}$; [`tendsto_sqrtSNRPDF_div_literalSqrtSNRPDF`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L221-L263) and [`neg_two_pow_ne_one`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L265-L268) prove `sqrtSNRPDF L ρ N x / literalSqrtSNRPDF L ρ N x → (-2)^N ≠ 1` as $x \to 0^+$.
  * [`tendsto_sqrtSNRPDF_div_nhdsGT_zero`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L179-L201) proves the repaired small-$x$ asymptotic with `(asympCoeff L / ρ)^N` and `(-Real.log (x / Real.sqrt ρ))^N`.

### 7. Typographical $\tan(\pi) = 0$ Collapse and Missing Factors in the Asymptotic BER Integral (`RIS_TWCL.tex` line 268, Eq. (25))

* **Printed statement**:
  $$\mathcal{P}_e = \frac{\left(\frac{2L\tan(\pi)}{\rho\pi}\right)^N}{2\Gamma(2N)} \int_0^\infty \mathrm{erfc}(\sqrt{x}) x^{N-1}\ln(\rho\sqrt{x})^N\,\mathrm{d}x.$$
* **Discrepancy**: Writing $\tan(\pi)$ instead of $\tan(\pi/L)$ makes the prefactor zero identically for every $N \ge 1$ since $\tan(\pi) = 0$. Furthermore, changing variables $w = x^2$ in $\int_0^\infty \frac{1}{2}\mathrm{erfc}(x) f_x(x)\,\mathrm{d}x$ gives prefactor $(4 L \tan(\pi/L) / (\rho \pi))^N / (4 \Gamma(2N))$ and logarithmic factor $\ln(\sqrt{\rho}/\sqrt{w})^N$ rather than $\ln(\rho\sqrt{w})^N$.
* **Lean counterexample & repair** ([`HighSNRIntegrals.lean`](Papers/arxiv_2101_03162/HighSNRIntegrals.lean)):
  * [`literalPe3Integral_eq_zero`](Papers/arxiv_2101_03162/HighSNRIntegrals.lean#L992-L995) proves `literalPe3Integral L ρ N = 0` for all $L, \rho$ and $N \ge 1$.
  * [`repairedPe3Integral_eq_erfc_integral`](Papers/arxiv_2101_03162/HighSNRIntegrals.lean#L807-L861) and [`tendsto_repairedPe3Integral_div`](Papers/arxiv_2101_03162/HighSNRIntegrals.lean#L867-L975) establish the change of variables and prove its exact high-SNR asymptotic equivalence to `asympBER_multiBit`.

### 8. Factor $(N+1)/(2N)$ Error in Multi-Bit Asymptotic BER and Coding Gain (`RIS_TWCL.tex` lines 288 and 328, Eqs. (27) and (31))

* **Printed statement**: For $L > 2$, Eq. (27) and Proposition 2's coding gain Eq. (31) print
  $$\mathcal{P}_e = \left(\frac{2L\tan(\pi/L)}{\pi}\right)^N \frac{\ln(\rho)^N \Gamma(N+\tfrac{1}{2})}{2\sqrt{\pi}(N+1)\Gamma(2N)}\rho^{-N}, \qquad \mathcal{G}_c = \left(\left(\frac{2L\tan(\pi/L)}{\pi}\right)^N \frac{\ln(\rho)^N \Gamma(N+\tfrac{1}{2})}{2\sqrt{\pi}(N+1)\Gamma(2N)}\right)^{-1/N}.$$
* **Discrepancy**: In integrating $\int_0^\infty \frac{1}{2}\mathrm{erfc}(x) x^{2N-1}\,\mathrm{d}x = \frac{\Gamma(N+1/2)}{4 N \sqrt{\pi}}$, the factor $4 N$ was miswritten as $2(N+1)$. Moreover, the missing factor of $2^N$ from Item 5 cancels the factor $(1/2)^N$ coming from $(-\ln(\sqrt{w}/\sqrt{\rho}))^N = ((\ln\rho)/2 - \ln\sqrt{w})^N$, leaving $((2 L \tan(\pi/L)/\pi)\ln\rho)^N$ intact while the denominator becomes $4 N \sqrt{\pi}\Gamma(2N)$ instead of $2(N+1)\sqrt{\pi}\Gamma(2N)$. The printed and true formulas agree at $N = 1$ (since $4 \cdot 1 = 2(1 + 1)$), and differ by $(N + 1)/(2N) < 1$ for every $N \ge 2$.
* **Lean counterexample & repair** ([`DiversityAnalysis.lean`](Papers/arxiv_2101_03162/DiversityAnalysis.lean)):
  * [`literalAsympBER_multiBit_one_eq`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L345-L348) and [`literalCodingGain_one_eq`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L550-L553) verify agreement at $N = 1$; [`tendsto_multiBit_avgBER_div_literalAsympBER`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L361-L371), [`tendsto_avgBER_div_literalCodingGain_multiBit`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L556-L570), and [`add_one_div_two_mul_lt_one`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L373-L375) prove that for $N \ge 2$ and $L > 2$, `avgBER / literalAsympBER_multiBit → (N + 1) / (2 * N) < 1`.
  * [`tendsto_multiBit_avgBER_div_asympBER_multiBit`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L312-L333) and [`proposition2_codingGain_asymptotic`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L523-L534) prove the repaired asymptotic BER and coding gain with denominator `4 * N * Real.sqrt Real.pi * Real.Gamma (2 * N)`.

### 9. Normalization Factor in the 1-Bit Normalized SNR PDF (`RIS_TWCL.tex` line 304, Eq. (28))

* **Printed statement**: For $L = 2$ and $\gamma/\rho = (\sum_{i=1}^N z_i)^2$, the source prints
  $$f_{\frac{\gamma}{\rho}}(\gamma) \approx \frac{2^{\frac{N}{2}-1}\gamma^{\frac{N}{2}-1}}{\Gamma(N)}\mathrm{e}^{-2\sqrt{\gamma}}.$$
* **Discrepancy**: Since $x/\sqrt{\rho} \sim \mathrm{Gamma}(N, 2)$ has PDF $\frac{2^N y^{N-1}}{\Gamma(N)}\mathrm{e}^{-2y}$, substituting $y = \sqrt{u}$ with Jacobian $\frac{\mathrm{d}y}{\mathrm{d}u} = \frac{1}{2}u^{-1/2}$ yields $\frac{2^{N-1} u^{N/2 - 1}}{\Gamma(N)}\mathrm{e}^{-2\sqrt{u}}$. The exponent of $2$ in Eq. (28) is misprinted as $N/2 - 1$ instead of $N - 1$, causing the printed expression to integrate to $2^{-N/2} < 1$ on $(0, \infty)$ for every $N \ge 1$. (Remarkably, Eq. (29), line 308 recovers the correct factor $2^{N-1}$.)
* **Lean counterexample & repair** ([`HighSNRIntegrals.lean`](Papers/arxiv_2101_03162/HighSNRIntegrals.lean)):
  * [`integral_Ioi_literalOneBitNormalizedSNRPDF`](Papers/arxiv_2101_03162/HighSNRIntegrals.lean#L1255-L1270), [`integral_Ioi_literalOneBitNormalizedSNRPDF_lt_one`](Papers/arxiv_2101_03162/HighSNRIntegrals.lean#L1274-L1278), and [`literalOneBitNormalizedSNRPDF_lt_oneBitNormalizedSNRPDF`](Papers/arxiv_2101_03162/HighSNRIntegrals.lean#L1282-L1299) prove that `literalOneBitNormalizedSNRPDF N` integrates to `2 ^ (-(N : ℝ) / 2) < 1` for all $N \ge 1$.
  * [`integral_Ioi_oneBitNormalizedSNRPDF`](Papers/arxiv_2101_03162/HighSNRIntegrals.lean#L1130-L1146), [`hasLaw_oneBit_normalizedSNR`](Papers/arxiv_2101_03162/HighSNRIntegrals.lean#L1150-L1207), and [`tendsto_oneBit_avgBER_div_asympBER_oneBit`](Papers/arxiv_2101_03162/HighSNRIntegrals.lean#L1393-L1444) prove unit normalization, the exact law for $L = 2$, and the verbatim validity of Eq. (29).

### 10. Omitted Factor $N$ and Propagated $(N+1)/(2N)$ Factor in Quantization Penalty (`RIS_TWCL.tex` lines 341–345, Eq. (32))

* **Printed statement**: Defining $\Psi(\rho, L) = 10\log_{10}(\mathcal{P}_e / \mathcal{P}_e^\infty)$, the source prints
  $$\Psi(\rho, L) = \begin{cases} 10\log\!\left(\dfrac{\rho^{N/2}}{\ln(\rho)^N}\dfrac{\Gamma(\frac{N}{2}+\frac{1}{2})(N+1)2^{2N-1}}{N\sqrt{\pi}}\right), & L = 2; \\ 10\log\!\left(\dfrac{L\tan(\pi/L)}{\pi}\right), & L > 2. \end{cases}$$
* **Discrepancy**: The $L = 2$ branch inherits the $(N+1)/(2N)$ discrepancy from Item 8, while the $L > 2$ branch independently omits an outer factor of $N$:
  * For $L = 2$, dividing Eq. (29) by the repaired infinite-resolution benchmark $\mathcal{P}_e^\infty = \frac{2^N (\ln\rho)^N \Gamma(N+1/2)}{4 N \sqrt{\pi}\Gamma(2N)} \rho^{-N}$ (using Legendre's duplication formula for $\Gamma(2N)$) gives $\frac{\Gamma(\frac{N}{2}+\frac{1}{2}) 2^{2N}}{\sqrt{\pi}}$ instead of $\frac{\Gamma(\frac{N}{2}+\frac{1}{2})(N+1)2^{2N-1}}{N\sqrt{\pi}}$, an additive offset of $10\log_{10}((N+1)/(2N)) < 0$ for all $N \ge 2$.
  * For $L > 2$, dividing the repaired $\mathcal{P}_e$ by $\mathcal{P}_e^\infty$ yields $(L\tan(\pi/L)/\pi)^N$, so $\Psi(\rho, L) = 10 N \log_{10}(L\tan(\pi/L)/\pi)$; the outer factor $N$ is omitted in Eq. (32).
* **Lean counterexample & repair** ([`DiversityAnalysis.lean`](Papers/arxiv_2101_03162/DiversityAnalysis.lean)):
  * [`literalQuantizationPenalty_one_eq`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L721-L727) verifies agreement at $N = 1$; [`literalQuantizationPenalty_two_ne`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L730-L751) and [`literalQuantizationPenalty_gt_two_ne`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L754-L765) prove strict discrepancy for all $N \ge 2$ in both the $L = 2$ and $L > 2$ branches.
  * [`quantizationPenalty_two_eq`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L631-L652), [`quantizationPenalty_of_gt_two_eq`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L654-L658), and [`tendsto_canonicalRIS_logb_avgBER_ratio`](Papers/arxiv_2101_03162/DiversityAnalysis.lean#L672-L706) establish the repaired formulas and their exact operational meaning as the high-SNR dB ratio limit of actual average BERs.
