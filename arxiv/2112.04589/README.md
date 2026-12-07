# Moments Estimators and Omnibus Chi-Square Tests for Some Usual Probability Laws

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Gorgui Gning, Aladji Babacar Niang, Modou Ngom, and Gane Samb Lo, *"Moments estimators and omnibus
chi-square tests for some usual probability laws"*, `arXiv:2112.04589v1` (2021).

## Formalization Notes

The notes below record mathematical statement discrepancies and domain clarifications identified
while formalizing the compiled LaTeX source of Gorgui Gning, Aladji Babacar Niang, Modou Ngom,
and Gane Samb Lo, *Moments estimators and omnibus chi-square tests for some usual probability laws*
(`arXiv:2112.04589v1`,
`2021_11_21_moment_estimator_gningNiang_Lo.tex`).

### 1. Influence Functions $H$ and $L$ in Theorem 1 (Gamma Law $\gamma(a, b)$)

#### Note

In Section 2.1, Theorem 1 (`2021_11_21_moment_estimator_gningNiang_Lo.tex:298–327`)
and Section 4.1 (lines 758–829), the printed influence functions $H$ and $L$ for
$(\hat{a}_n, \hat{b}_n) = (\overline{X}_n^2 / S_n^2, \overline{X}_n / S_n^2)$ under
$\gamma(a, b)$ omit factors of $\mu$ and contain sign/factor typos:

1. **Formula for $H$**: In Section 4.1 (lines 824–827), expanding
   $$H = \frac{2\mu}{\sigma^2} h_1 - \frac{\mu^2}{\sigma^4}(h_2 - 2\mu h_1)
       = \frac{2\mu \sigma^2 + 2\mu^3}{\sigma^4} h_1 - \frac{\mu^2}{\sigma^4} h_2
       = \frac{2\mu(\sigma^2 + \mu^2)}{\sigma^4} h_1 - \frac{\mu^2}{\sigma^4} h_2,$$
   the numerator $2\mu \sigma^2 + 2\mu^3$ is printed at line 825 as $2\mu \sigma^2 + 2\mu$ and
   factored at line 827 as $2\mu(\sigma^2 + 1)$ (`gammaProofH`). Theorem 1 (line 315) repeats
   $2\mu(\sigma^2 + 1)$ and also flips the minus sign before $\frac{\mu^2}{\sigma^4} h_2$ to a
   plus sign (`gammaPaperH`). When $\mu = a / b = 1$ ($a = b$), `gammaProofH a a = gammaH a a`,
   whereas for every $a \ne b$ ($a > 0, b > 0$), `gammaProofH` and `gammaPaperH` differ from the
   true influence function `gammaH` (in addition, line 818 prints the leading constant of
   $\hat{a}_n$ as $\mu / \sigma^2$ rather than $\mu^2 / \sigma^2 = a$).
2. **Formula for $L$**: In Section 4.1 (lines 804–812), expanding
   $$L = \frac{1}{\sigma^2} h_1 - \frac{\mu}{\sigma^4}(h_2 - 2\mu h_1)
       = \frac{\sigma^2 + 2\mu^2}{\sigma^4} h_1 - \frac{\mu}{\sigma^4} h_2,$$
   Theorem 1 (line 319) prints $\frac{\sigma^2 + 2\mu}{\sigma^4} h_1 - \frac{\mu}{\sigma^4} h_2$
   (`gammaPaperL`, omitting one factor of $\mu$ in $2\mu^2$), while line 812 prints
   $\left(\frac{\sigma^2 + 2\mu h_1}{\sigma^4}\right) h_1 - \frac{\mu}{\sigma^4} h_2$.

#### Formalized Counterexamples (`Papers/arxiv_2112_04589/Gamma.lean`)

- `Papers.arxiv_2112_04589.variance_gammaPaperH_ne_gammaH_two_three`,
  `Papers.arxiv_2112_04589.posDef_gammaPaperCovMatrix_two_three`, and
  `Papers.arxiv_2112_04589.not_tendstoInDistribution_gammaEst_paperCovMatrix_two_three`:
  for $(a, b) = (2, 3)$ (the paper's primary simulation parameter pair in Table 1),
  $\mathrm{Var}_{\gamma(2,3)}(H_{\mathrm{paper}}) = 590 \ne 12 = \mathrm{Var}_{\gamma(2,3)}(H)$,
  and the literal covariance matrix is non-degenerate (`PosDef`), yet
  $\sqrt{n}(\hat{a}_n - 2, \hat{b}_n - 3)$ does not converge in distribution to
  $\mathcal{N}_2(0, \Sigma_{\mathrm{paper}})$.
- `Papers.arxiv_2112_04589.variance_gammaProofH_ne_gammaH_two_three`,
  `Papers.arxiv_2112_04589.posDef_gammaProofCovMatrix_two_three`, and
  `Papers.arxiv_2112_04589.not_tendstoInDistribution_gammaEst_proofCovMatrix_two_three`:
  likewise at $(a, b) = (2, 3)$, $\mathrm{Var}_{\gamma(2,3)}(H_{\mathrm{proof}}) = 62 \ne 12$,
  refuting convergence to $\mathcal{N}_2(0, \Sigma_{\mathrm{proof}})$.
- `Papers.arxiv_2112_04589.variance_gammaPaperL_ne_gammaL_one_three`,
  `Papers.arxiv_2112_04589.posDef_gammaPaperCovMatrix_one_three`, and
  `Papers.arxiv_2112_04589.not_tendstoInDistribution_gammaEst_paperCovMatrix_one_three`:
  at $(a, b) = (1, 3)$, $\mathrm{Var}_{\gamma(1,3)}(L_{\mathrm{paper}}) = 117 \ne 45 =
  \mathrm{Var}_{\gamma(1,3)}(L)$, giving a counterexample to convergence to the printed covariance matrix in the
  second coordinate as well.
- All three counterexamples and the positive witness for Theorem 1 are realized jointly on
  i.i.d. `Measure.infinitePi` probability spaces in
  `Papers.arxiv_2112_04589.exists_gammaEst_witness_and_counterexamples`.
- **Amended Theorem 1**: `Papers.arxiv_2112_04589.tendstoInDistribution_gammaEst` and
  `Papers.arxiv_2112_04589.tendstoInDistribution_gammaOmnibusChiSq` prove the full Theorem 1
  conclusions for all $a > 0, b > 0$ using `gammaH` and `gammaL`.

### 2. Estimator Denominator Sign in Section 4.2 (Beta Law $\beta(a, b)$)

#### Note

In Section 4.2 (`2021_11_21_moment_estimator_gningNiang_Lo.tex:837,843`), the moment estimators are
printed with denominator $\overline{X}_n^2 - \overline{X_n^2}$ (`betaSec4PaperEstA`,
`betaSec4PaperEstB`), reversing the variance denominator $\overline{X_n^2} - \overline{X}_n^2$
from Section 2.2 (lines 359–360) and subsequent Section 4.2 lines 881–945. This negates both
estimators everywhere ($\hat{a}_{\mathrm{paper}} = -\hat{a}_n$, $\hat{b}_{\mathrm{paper}} =
-\hat{b}_n$).

#### Formalized Counterexamples (`Papers/arxiv_2112_04589/Beta.lean`)

- `Papers.arxiv_2112_04589.betaSec4PaperEstA_eq_neg_betaEstA` and
  `Papers.arxiv_2112_04589.betaSec4PaperEstB_eq_neg_betaEstB`: exact negation identities.
- `Papers.arxiv_2112_04589.betaSec4Paper_population_ne`: at the population moments
  $(\mu, m_2)$ of `betaMeasure a b` ($a > 0, b > 0$), $\mu^2 - m_2 \ne 0$ and the printed
  Section 4.2 formulas evaluate to $-a \ne a$ and $-b \ne b$.
- `Papers.arxiv_2112_04589.betaSec4PaperEst_ne_two_samples`: concrete 2-sample witness
  $X_0 = 1/4, X_1 = 3/4 \in (0, 1)$ where $\overline{X}_2^2 - \overline{X_2^2} = -1/16 \ne 0$
  and both printed estimators give $-3/2 \ne 3/2$.

### 3. Density Factor, Substitution Denominator, $\beta$, and $H$ in Theorem 4 (Fisher Law $\mathcal{F}(a, b)$)

#### Discrepancies

1. **Printed density numerator (Section 2.4, line 467)**: Line 467 prints the numerator factor
   of the Fisher–Snedecor PDF as $a^{1/2} b^{1/2}$ instead of $a^{a/2} b^{b/2}$ (`fisherPaperPDF`).
2. **Printed $\hat{a}_n$ substitution denominator (Section 4.4, line 1026)**: Substituting
   $\hat{b}_n$ into $S_n^2$ prints denominator $S^2(b - 2)^2(b - 4) - 2 b^4$ (copy-paste typo for
   $- 2 b^2$; lines 1046–1047 cancel to $- 2 b^2$ correctly).
3. **Sign and algebraic derivation of $\beta$ and $H$ (lines 508, 514, and 1063–1138)**:
   - **Line 1069 vs. line 1070 ($L_1$)**: Line 1069 correctly gives
     $L_1 = -\sigma^2 h_1 + (2 - \mu)(h_2 - 2\mu h_1)$, which expands to
     $-(\sigma^2 + 2\mu(2 - \mu)) h_1 + (2 - \mu) h_2$, but line 1070 drops the overall minus sign
     on the $h_1$-term and prints $(\sigma^2 + 2\mu(2 - \mu)) h_1 + (2 - \mu) h_2$.
   - **Lines 1104 and 1124 ($\beta$ and $L_3$)**: Subtracting $L_2 = \mu(3\mu - 2) h_1$ propagates
     that sign flip into $L_3 = [\sigma^2 + 2\mu(2 - \mu) - \mu(3\mu - 2)] h_1 + (2 - \mu) h_2$
     and $\beta_{\mathrm{paper}} = \sigma^2 + 2\mu(2 - \mu) - \mu(3\mu - 2)$ (`fisherPaperBeta`,
     repeated in Theorem 4, line 514), whereas the true coefficient is
     $\beta = -\sigma^2 - 2\mu(2 - \mu) - \mu(3\mu - 2)$ (`fisherBeta`).
   - **Line 1110 vs. line 1117 ($H$)**: Line 1110 expands the numerator of $\hat{a}_n$ as
     $2\mu^2 + n^{-1/2} \mathbb{G}_n(4\mu h_1) + o(n^{-1/2})$, but line 1117 writes
     $\frac{2\mu}{\alpha} h_1 - \frac{2\mu^2}{\alpha^2} L_3$ (dropping the factor $2$ from $4\mu$).
   - **Lines 1136–1137 and Theorem 4 (line 508)**: Line 1136 replaces $\alpha$ by $\beta$ in the
     first term and omits $\beta$ from the $h_1$-coefficient of $L_3$, printing
     $\left(\frac{4}{\beta}\mu - \frac{2\mu^2}{\beta}\right) h_1 - \frac{2\mu^2(2 - \mu)}{\beta^2} h_2$
     instead of $\frac{4\mu}{\alpha} h_1 - \frac{2\mu^2}{\alpha^2} L_3$, and collapses this in
     line 1137 and Theorem 4 (line 508) to
     $H_{\mathrm{paper}} = \frac{2\mu(2 - \mu)}{\beta_{\mathrm{paper}}} h_1 - \frac{2\mu^2(2 - \mu)}{\beta_{\mathrm{paper}}^2} h_2$ (`fisherPaperH`).

#### Formalized Counterexamples (`Papers/arxiv_2112_04589/Fisher.lean`)

- `Papers.arxiv_2112_04589.fisherPaperPDF_ne_fisherSnedecorPDFReal_four_sixteen`: refutes
  `fisherPaperPDF` at $(a, b, x) = (4, 16, 1)$ against `fisherSnedecorPDFReal 4 16 1`.
- `Papers.arxiv_2112_04589.fisher_a_substitution_paper_ne_two_ten`: at the population moments
  of $\mathcal{F}(2, 10)$, the line 1026 denominator yields $-19000$ and the printed formula
  produces $-8/95 \ne 2$.
- `Papers.arxiv_2112_04589.variance_fisherPaperH_ne_fisherH_two_ten`,
  `Papers.arxiv_2112_04589.posDef_fisherPaperCovMatrix_two_ten`,
  `Papers.arxiv_2112_04589.not_tendstoInDistribution_fisherEst_paperCovMatrix_two_ten`, and
  `Papers.arxiv_2112_04589.exists_fisherEst_witness_and_counterexample`:
  for $(a, b) = (2, 10)$ ($a > 0, b > 8$),
  $\mathrm{Var}_{\mathcal{F}(2,10)}(H_{\mathrm{paper}}) \ne \mathrm{Var}_{\mathcal{F}(2,10)}(H)$
  and the literal covariance matrix is positive definite, yet on an i.i.d. `Measure.infinitePi`
  probability space $\sqrt{n}(\hat{a}_n - 2, \hat{b}_n - 10)$ does not converge in distribution to
  $\mathcal{N}_2(0, \Sigma_{\mathrm{paper}})$.
- **Amended Theorem 4**: `Papers.arxiv_2112_04589.tendstoInDistribution_fisherEst` and
  `Papers.arxiv_2112_04589.tendstoInDistribution_fisherOmnibusChiSq` prove Theorem 4 using
  `fisherAlpha`, `fisherBeta`, and `fisherH`.

### 4. Additional Domain Thresholds and Minor Typographical Notes

- **Functional empirical process and sample moments (Section 1, lines 129, 135, 211)**: Line 135
  writes "defined on $\mathbb{R}$" while line 129 states a metric space $(S, d)$ (`MemFepClass`
  works on any `[MeasurableSpace S]`), and line 211 writes $\overline{X}_{k,n} = \overline{X}_n$
  omitting $k = 1$ (`sampleRawMoment_one`).
- **Parameter domain for Fisher law fourth moments (Section 2.4, lines 480 & 493)**: The variance
  $\sigma^2 = \frac{2 b^2(a + b - 2)}{a(b - 2)^2(b - 4)}$ requires $b > 4$, while square-integrability
  of $h_2(x) = x^2$ (existence of fourth moments in $\Gamma(h_2, h_2)$) requires $b > 8$.
  `Fisher.lean` formalizes Theorem 4 under $a > 0, b > 8$ and proves sharpness of this threshold in
  `not_memLp_h2_fisherSnedecorMeasure_of_le_eight` ($0 < b \le 8$) and
  `not_memLp_fisherH_of_four_lt_le_eight` ($4 < b \le 8$). Also, line 464 describes
  $Z_1 \sim \gamma(a, 1/2)/a$ and $Z_2 \sim \gamma(b, 1/2)/b$ instead of $\gamma(a/2, 1/2)/a$ and
  $\gamma(b/2, 1/2)/b$.
- **Gamma integral lower bound (Section 2.1, line 274)**: The display equation defines
  $\Gamma(a) = \int_a^{+\infty} x^{a-1} e^{-x}\,dx$ instead of $\int_0^{+\infty} x^{a-1} e^{-x}\,dx$;
  the formalization uses Mathlib's `Real.Gamma`.
- **Beta density upper support bound (Section 2.2, line 335)**: The printed PDF writes
  $f(x) = \frac{x^{a-1}(1-x)^{b-1}}{B(a,b)}, x > 0$, omitting $x < 1$; `Beta.lean` uses
  `TauCeti.Probability.betaMeasure a b` (`betaPDFReal_of_mem_Ioo` on `(0, 1)`).
- **Uniform domain and Section 4.3 notation swap / sign typo (lines 396, 955, 972–1003)**:
  Section 2.3 and Section 4.3 headings state $a > 0, b > a$, whereas Theorem 3 holds for all
  $a < b$; `Uniform.lean` proves Theorem 3 on the full domain $a < b$. In the Section 4.3 proof,
  the labels $H$ and $L$ are swapped relative to Theorem 3 (lines 443 & 449), line 972 omits the
  $o_p(n^{-1/2})$ remainder in $S_n^2$, line 984 writes $a_n$ for $\hat{a}_n$, and line 997 prints
  $\hat{b}_n = \mu - \lambda \sigma + \dots$ instead of $\mu + \lambda \sigma + \dots$;
  Theorem 3 itself states $H$ and $L$ accurately, and `Uniform.lean` follows Theorem 3.
- **Section 3 simulation formulas, Gamma parameter captions, and degrees-of-freedom typos
  (lines 554, 577, 587, 670, 691, 696, 723–736)**: Line 554 captions Table 1 for
  $(a, b) = (2, 3)$ even though it covers three Gamma pairs `(2, 3)`, `(3, 10)`, `(10, 3)`;
  line 577 prints `DB[j] = \sqrt{n}(bchap - a)` for `bchap - b`; line 587 prints `SigmaLEMP` as
  the squared average of `VH` (copy-paste for `VL`); line 691 prose (matching
  `2021_10_14_moment_estimator_gningNiang_Lo_scripts.tex:7`) gives Gamma parameters $a = 2, b = 3$,
  whereas Tables 5, 6, and 7 (lines 670, 696, 736) caption $a = 10$ and $b = 3$;
  and lines 723, 726, and 729 print $\sim \chi_1^2$ instead of $\sim \chi_2^2$ (line 727 also
  duplicates `QEMPDB` for `QNSAMP`), whereas Eq. (1.4) (line 254), Theorems 1–4, and
  `tendstoInDistribution_omnibusChiSqStat` give the $\chi_2^2$ (`chiSquaredMeasure 2`) limit.
- **Remainder notation and scaling typos across Section 4 (lines 776–792, 862–952, 978–997,
  1082–1111)**: Section 4 repeatedly prints $O_p(n^{-1/2})$ (or $o_{\mathbb{a}}(n^{-1/2})$ at line
  1110) for the $o_p(n^{-1/2})$ remainder; line 786 writes $(1 - 1/n)^{-1} = 1 + O_p(1)$; line 882
  prints $-n^{1/2}$ instead of $-n^{-1/2}$; line 937 prints $\overline{X}_n - X_n^2$ and
  $B_1(n)/B_2(n)$; line 952 has a trailing minus sign in $(\sigma^2 + \mu - m_2 -)$; line 1082 omits
  $n^{-1/2}$ before $\mathbb{G}_n(h_1)$; line 1095 writes `(4.17)/(4.19)` for the
  difference; and lines 1110–1111 place $\mathbb{G}_n(H)$ inside the denominator.

## Source & Attribution

- **Title**: *Moments estimators and omnibus chi-square tests for some usual probability laws*
- **Author(s)**: Gorgui Gning, Aladji Babacar Niang, Modou Ngom, Gane Samb Lo
- **Copyright**: Copyright © 2021 Gorgui Gning, Aladji Babacar Niang, Modou Ngom, Gane Samb Lo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.04589 (`arXiv:2112.04589v1`); arXiv stat.ME (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical definitions, lemmas, theorems, derivations, and non-vacuity
witnesses in the compiled LaTeX source
(`2021_11_21_moment_estimator_gningNiang_Lo.tex`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Functional Empirical Process (`fep`) and Omnibus $\chi_2^2$ Framework (Section 1 & Section 3(D)–(E))**:
   - The square-integrable observable class $\mathcal{F}(S)$ (`MemFepClass`), integrability
     properties (Eqs. (1.1) and (1.2)), the functional empirical process
     $\mathbb{G}_n(f)$ (`fep`), linearity, and the multivariate Gaussian weak-convergence lemma
     (Lemma 1, `tendstoInDistribution_fepVec`).
   - Empirical moments `sampleRawMoment`, `sampleMean`, `sampleSecondMoment`,
     `sampleCenteredMoment`, and unbiased sample variance `sampleVariance` backed by
     `ProbabilityTheory.finsetSampleMean`, `ProbabilityTheory.sampleCentralMoment`, and
     `ProbabilityTheory.besselSampleVariance` (with population moments and variances on
     `ProbabilityTheory.moment` and `ProbabilityTheory.variance`), exact FEP decompositions,
     and reusable Fréchet-derivative FEP linearizations in probability
     (`tendsto_fep_linearization_of_sampleMomentVec`,
     `tendsto_fep_linearization_of_sampleMeanVarVec`).
   - Two-parameter asymptotic covariance matrices (`twoParamCovMatrix`), strict positive
     definiteness criteria (`posDef_twoParamCovMatrix_of_det_ne_zero`,
     `posDef_twoParamCovMatrix_of_quadratic`), joint bivariate Gaussian convergence
     (`tendstoInDistribution_of_fep_linearization`, Eq. (1.3)), standardized coordinate
     statistics `stdEstA` and `stdEstB` (Section 3(D)), Mahalanobis $\chi_2^2$ law
     (`hasLaw_mahalanobisForm_twoParamCovMatrix_of_det_ne_zero`), omnibus $\chi_2^2$ convergence
     (`omnibusChiSqStat`, `tendstoInDistribution_omnibusChiSqStat`, Eq. (1.4)), and an
     active `Measure.infinitePi` non-vacuity witness (`exists_fepVec_and_omnibus_witness`).
2. **Four Parametric Law Families (Section 2 & Section 4)**:
   - **Gamma law $\gamma(a, b)$ ($a > 0, b > 0$)**: PDF, general $k$-th moment product formula,
     moment estimators $(\hat{a}_n, \hat{b}_n)$, FEP linearizations, positive-definite covariance
     matrix, repaired bivariate Gaussian limit (`tendstoInDistribution_gammaEst`), omnibus
     $\chi_2^2$ test (`tendstoInDistribution_gammaOmnibusChiSq`, Theorem 1),
     compiling counterexamples to the printed `gammaPaperH`, `gammaProofH`, and `gammaPaperL`
     influence functions at $(a, b) = (2, 3)$ and $(1, 3)$, and an active `Measure.infinitePi`
     witness (`exists_gammaEst_witness_and_counterexamples`).
   - **Beta law $\beta(a, b)$ ($a > 0, b > 0$)**: PDF on `(0, 1)`, Beta–Gamma identity, first
     two moments, moment estimators $(\hat{a}_n, \hat{b}_n)$, intermediate statistics
     $A_n, B_n, C_n$, FEP linearizations, positive-definite covariance matrix, bivariate Gaussian
     limit (`tendstoInDistribution_betaEst`), omnibus $\chi_2^2$ test
     (`tendstoInDistribution_betaOmnibusChiSq`, Theorem 2), Section 4.2
     denominator sign counterexamples (`betaSec4PaperEstA`, `betaSec4PaperEstB`,
     `betaSec4Paper_population_ne`, `betaSec4PaperEst_ne_two_samples`), and an active
     `Measure.infinitePi` witness (`exists_betaEst_and_omnibusChiSq_witness`).
   - **Uniform law $\mathcal{U}(a, b)$ ($a < b$)**: PDF, moments, scaling constant
     $\lambda = \sqrt{12} / 2$, moment estimators $(\hat{a}_n, \hat{b}_n)$, delta-method expansion
     of $\sqrt{S_n^2}$, positive-definite covariance matrix, bivariate Gaussian limit
     (`tendstoInDistribution_uniformEst`, proved for all $a < b$, generalizing Section 2.3's
     stated $0 < a < b$), omnibus $\chi_2^2$ test (`tendstoInDistribution_uniformOmnibusChiSq`,
     Theorem 3), and an active `Measure.infinitePi` witness
     (`exists_uniformEst_and_omnibusChiSq_witness`).
   - **Fisher–Snedecor law $\mathcal{F}(a, b)$ ($a > 0, b > 8$)**: PDF, first two moments,
     moment estimators $(\hat{a}_n, \hat{b}_n)$, intermediate quantities $\alpha, \beta, L_1, L_2, L_3$,
     FEP linearizations, positive-definite covariance matrix, repaired bivariate Gaussian limit
     (`tendstoInDistribution_fisherEst`), omnibus $\chi_2^2$ test
     (`tendstoInDistribution_fisherOmnibusChiSq`, Theorem 4),
     sharpness of the $b > 8$ fourth-moment threshold
     (`not_memLp_h2_fisherSnedecorMeasure_of_le_eight`,
     `not_memLp_fisherH_of_four_lt_le_eight`), compiling counterexamples to the printed
     `fisherPaperPDF` numerator factor (`fisherPaperPDF_ne_fisherSnedecorPDFReal_four_sixteen`),
     line 1026 substitution denominator (`fisher_a_substitution_paper_ne_two_ten`), and
     `fisherPaperH` / `fisherPaperBeta` formula at $(a, b) = (2, 10)$, and an active
     `Measure.infinitePi` witness (`exists_fisherEst_witness_and_counterexample`).

Section 3(A)–(C) and the appendices (`2021_10_14_moment_estimator_gningNiang_Lo_scripts.tex` and
`2021_10_14_moment_estimator_gningNiang_Lo_graphes.tex`) contain Monte-Carlo R simulation scripts,
empirical tables, and QQ/Parzen diagnostic plots rather than mathematical theorems; their
analytical test statistics (`stdEstA`, `stdEstB`, `omnibusChiSqStat`) are formalized in
`FepAndOmnibus.lean`. Repairable formula discrepancies in Theorem 1, Section 4.2, and Theorem 4
(together with their compiling counterexamples and full proofs of the corrected limit theorems) and
minor domain/typographical notes are documented in `## Formalization Notes`.

## Module Map

| File | Namespace | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2112_04589.lean` | — | Top-level umbrella importing all paper modules |
| `Papers/arxiv_2112_04589/Fep.lean` | `Papers.arxiv_2112_04589` | FEP definitions, Lemma 1 (`tendstoInDistribution_fepVec`), canonical sample-moment statistics, and reusable Fréchet-derivative FEP linearizations |
| `Papers/arxiv_2112_04589/FepAndOmnibus.lean` | `Papers.arxiv_2112_04589` | Two-parameter covariance matrices, bivariate CLT bridge, Section 3(D)–(E) standardized and omnibus $\chi_2^2$ test statistics, and non-vacuity witness |
| `Papers/arxiv_2112_04589/Gamma.lean` | `Papers.arxiv_2112_04589` | Gamma law $\gamma(a, b)$ moments, estimators, Theorem 1, counterexamples, and non-vacuity witness |
| `Papers/arxiv_2112_04589/Beta.lean` | `Papers.arxiv_2112_04589` | Beta law $\beta(a, b)$ moments, estimators, Theorem 2, Section 4.2 counterexamples, and non-vacuity witness |
| `Papers/arxiv_2112_04589/Uniform.lean` | `Papers.arxiv_2112_04589` | Uniform law $\mathcal{U}(a, b)$ moments, estimators, Theorem 3 ($a < b$), and non-vacuity witness |
| `Papers/arxiv_2112_04589/Fisher.lean` | `Papers.arxiv_2112_04589` | Fisher–Snedecor law $\mathcal{F}(a, b)$ moments, estimators, Theorem 4, $b > 8$ sharpness, counterexamples, and witness |
