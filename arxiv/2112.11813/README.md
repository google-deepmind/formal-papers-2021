# Weak Poissonian Correlations (`arXiv:2112.11813`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Manuel Hauke and Agamemnon Zafeiropoulos,
*Weak Poissonian Correlations* (`arXiv:2112.11813`, published in *Annali di Matematica Pura ed
Applicata*, 2024).

## Formalization Notes

The notes below record mathematical discrepancies and minor notation typos between the compiled
source (`main.tex`, `arXiv:2112.11813`) and the exact statements verified in Lean 4.

### 1. Missing Scale Restriction $s \le N^\beta$ in Lemma 10 (`main.tex`, line 334, lower bound on $I_\beta(s, N)$)

- **Compiled statement**: Lemma 10 states that for any $0 \le \beta \le 1$, any $s > 0$, and any
  $N \ge 1$,
  $$I_\beta(s, N) \ge s^2,$$
  deducing $\int_0^1 F_\beta(t, s, N)\,\mathrm{d}t = s$ before applying Cauchy–Schwarz.
- **Counterexample**: When $s > N^\beta$, every torus ball $B(x_n, s / (2 N^\beta))$ covers the
  entire unit interval $[0, 1]$, so $F_\beta(t, s, N) = N^\beta$ identically for all
  $t \in [0, 1]$ and $I_\beta(s, N) = N^{2\beta} < s^2$. Explicitly, for the constant sequence
  $x_n = 0$ with $N = 1$ (any $0 \le \beta \le 1$) and any $s > 1$, we have
  $I_\beta(s, 1) = 1 < s^2$. This counterexample is formalized in
  `Papers.arxiv_2112_11813.localCountSqIntegral_const_lt_sq`
  (`Papers/arxiv_2112_11813/Definitions.lean`).
- **Resolution**: `Papers.arxiv_2112_11813.integral_localCountFun_eq` and
  `Papers.arxiv_2112_11813.sq_le_localCountSqIntegral` establish
  $\int_0^1 F_\beta(t, s, N)\,\mathrm{d}t = s$ and $s^2 \le I_\beta(s, N)$ under the exact
  hypothesis $s \le N^\beta$ (together with $0 \le s$ and $N \ge 1$). For any fixed $s > 0$
  with $\beta > 0$ this holds eventually as $N \to \infty$, and for $\beta = 0$ it holds for all
  $0 < s \le 1$.

### 2. Boundary Restriction $s_0 \le 1/2$ at $\beta = 0$ in Lemma 9 (`main.tex`, lines 277–289, integral equivalence for $I_\beta(s, N)$)

- **Compiled statement**: Lemma 9 states the equivalence of
  (i) $\lim_{N \to \infty} R_2(\beta; s, N) = 2s$ for all $s < s_0$,
  (ii) $\lim_{N \to \infty} \frac{1}{s}\int_0^s R_2(\beta; \sigma, N)\,\mathrm{d}\sigma = s$
  for all $s < s_0$, and
  (iii) $\lim_{N \to \infty} I_\beta(s, N) = s^2$ (for $\beta < 1$) or $s^2 + s$ (for $\beta = 1$)
  for all $s < s_0$, for arbitrary $0 \le \beta \le 1$ and $s_0 > 0$.
- **Counterexample**: The proof relies on
  $\lambda(B(x_m, s / (2 N^\beta)) \cap B(x_n, s / (2 N^\beta))) = \{s / N^\beta - \|x_n - x_m\|\}^+$,
  which requires $s / N^\beta \le 1 / 2$. When $\beta = 0$, this condition becomes $s \le 1 / 2$
  for all $N$. Taking $\beta = 0$, $s_0 = 1$, and any sequence $x : \mathbb{N} \to [0, 1]$ with
  classical PPC (hence $0$-PPC by `hasBetaPPC_of_lt`), the subadditivity bound
  $I_0(s, N) \le 4 I_0(s/2, N)$ together with $s^2 \le I_0(s, N)$ gives
  $\lim_{N \to \infty} I_0(s, N) = s^2$ for every $0 < s < 1$ (so (iii) holds on $(0, 1)$),
  whereas $R_2(0; 3/4, N) \le 1 < 3/2 = 2 \cdot (3/4)$ for all $N$, so (i) fails at $s = 3/4$.
  This counterexample is formalized in
  `Papers.arxiv_2112_11813.integral_equivalence_zero_erratum_witness`
  (`Papers/arxiv_2112_11813/Counterexamples.lean`).
- **Resolution**: `Papers.arxiv_2112_11813.integral_equivalence_tfae` formalizes the three-way
  equivalence for all $0 \le \beta \le 1$ and $s_0 \in \mathbb{R}$ under the sharp hypothesis
  $\beta = 0 \implies s_0 \le 1 / 2$.

### 3. Box-Integral Restriction and Constant in Section 9 (`main.tex`, lines 907, 929)

- **Compiled steps**:
  1. In the proof of Lemma 14 (equivalence for higher-order correlations, `main.tex`, line 907,
     box-integral lower bound), the lower bound
     $\int_{[0, s]^{k-1}} R_k^*(\beta; \mathcal{R}_\mathbf{t}, N)\,\mathrm{d}\mathbf{t} \ge s^{2(k-1)}$
     is stated for all $N \ge 1$ without requiring $s / N^\beta \le 1 / 2$ (in particular
     $s \le 1 / 2$ when $\beta = 0$), which is needed to avoid torus wraparound when relating
     $\sum_i \int_0^s y_i(-t, t)\,\mathrm{d}t$ to $I_\beta(s, N)$.
  2. At `main.tex`, line 929, the final integral inequality writes
     $s^{2(k-1)} + \varepsilon s^{k-1} - \eta \lambda(\mathcal{C}_0)$, whereas the inequality
     (line 904) on $\mathcal{C}_0$ has subtraction $\frac{\eta}{2}$, yielding
     $s^{2(k-1)} + \varepsilon s^{k-1} - \frac{\eta}{2}\lambda(\mathcal{C}_0)$ (which still
     yields the same contradiction for $\varepsilon > 0$ sufficiently small).
- **Counterexample**: For any $0 \le \beta \le 1$, taking $k = 2$, $N = 2$,
  $s = \frac{3}{4} \cdot 2^\beta$ (so $0 < s < N^\beta$ and $s / N^\beta = 3 / 4 > 1 / 2$), and the
  $[0, 1]$-valued sequence $x_1 = 0$, $x_n = 1 / 2$ ($n \ne 1$), a direct calculation gives
  $\int_0^s R_2^*(\beta; [-t, t], 2)\,\mathrm{d}t = \frac{1}{2} \cdot 2^{2\beta} < \frac{9}{16} \cdot 2^{2\beta} = s^2$
  (in particular, at $\beta = 0$ and $s = 3 / 4$, the integral is $1 / 2 < 9 / 16$). This
  counterexample is formalized in
  `Papers.arxiv_2112_11813.integral_higherCorrStar_symm_lt_witness`
  (`Papers/arxiv_2112_11813/HigherOrderEquivalence.lean`).
- **Resolution**: `Papers.arxiv_2112_11813.integral_higherCorrStar_symm_ge` requires
  $s / N^\beta \le 1 / 2$, and the contradiction in
  `Papers.arxiv_2112_11813.equivalent_k_correl_tfae` and
  `Papers.arxiv_2112_11813.equivalent_k_correl_zero_tfae` uses the exact $\frac{\eta}{2}$
  margin with $s = 1 / 2$ when $\beta = 0$.

### 4. Minor Notation Typos in Sections 1.3 and 1.4 (`Definitions.lean`)

- **Higher-order correlation index (Section 1.3)**: In the display defining
  $R_k(\beta; \mathcal{R}, N)$ over distinct indices $i_1, \dots, i_k \le N$, the last coordinate
  of the $(k - 1)$-tuple of signed differences is printed as $(\!(x_{i_1} - x_{i_{k-1}})\!)$
  instead of $(\!(x_{i_1} - x_{i_k})\!)$. The formalization (`higherCorr` and `higherCorrStar` in
  `Papers/arxiv_2112_11813/Definitions.lean`) uses the intended $k$-tuple with coordinates
  $x_{i_1} - x_{i_2}, \dots, x_{i_1} - x_{i_k}$.
- **Distance to the nearest integer and signed distance modulo $1$ (Section 1.4)**:
  1. The nearest-integer distance is printed as $\|x\| = \min\{|x - k| : k \in \mathbb{N}\}$
     rather than $k \in \mathbb{Z}$; the formalization uses the standard nearest-integer distance
     `Real.distInt`.
  2. The piecewise formula for the signed distance modulo $1$, $(\!(x)\!)$, prints the first
     condition as $0 \le x \le \tfrac{1}{2}$ (rather than $0 \le \{x\} \le \tfrac{1}{2}$) and the
     second branch as $1 - \{x\}$ (rather than $\{x\} - 1$). The formalization
     (`Papers.arxiv_2112_11813.signedDistModOne`) uses the intended signed distance in
     $(-\tfrac{1}{2}, \tfrac{1}{2}]$.

## Source & Attribution

- **Title**: *Weak Poissonian Correlations*
- **Author(s)**: Manuel Hauke, Agamemnon Zafeiropoulos
- **Copyright**: Copyright © 2024 Manuel Hauke, Agamemnon Zafeiropoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.11813 (`arXiv:2112.11813v1`); DOI: https://doi.org/10.1007/s10231-024-01463-x; Annali di Matematica Pura ed Applicata
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, preliminary integral bounds, structural theorems, counterexamples, metric
estimates, and higher-order correlation results from the compiled source
(`main.tex`, Sections 1–9) are formalized in
`namespace Papers.arxiv_2112_11813` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Reused equidistribution, discrepancy, nearest-integer distance,
and Meissel–Mertens prerequisites are imported from canonical `PaperLib` modules
(`PaperLib.NumberTheory.Equidistribution.Basic`,
`PaperLib.NumberTheory.Equidistribution.Discrepancy`,
`PaperLib.NumberTheory.Discrepancy.Sequence`, and
`PaperLib.NumberTheory.EulerProduct.MeisselMertens`).

## Module Map

- **`Papers/arxiv_2112_11813.lean`**: top-level umbrella re-exporting all nine submodules.
- **`Papers/arxiv_2112_11813/Definitions.lean`** (Sections 1.1, 1.3, 1.4, 2, 9): signed distance
  modulo $1$ (`signedDistModOne`), torus balls (`torusBall`), $\beta$-pair correlation
  (`pairCorr`, `HasBetaPPC`, `HasPPC`), local count function and $L^2$ integral
  (`localCountFun`, `localCountSqIntegral`), higher-order correlations (`higherCorr`,
  `higherCorrStar`, `HasHigherBetaPPC`), Lemma 9 (`integral_equivalence_tfae`,
  `hasBetaPPC_iff_tendsto_localCountSqIntegral`, `hasBetaPPC_zero_iff_lt_half`,
  `hasBetaPPC_zero_iff_tendsto_localCountSqIntegral`), and Lemma 10 (`integral_localCountFun_eq`,
  `sq_le_localCountSqIntegral`, plus boundary witness `localCountSqIntegral_const_lt_sq`).
- **`Papers/arxiv_2112_11813/EquidistributionAndSmallScales.lean`** (Sections 1.1, 3, 4, 6):
  Theorem 1 (`hasBetaPPC_zero_iff_isEquidistributedModOne`), Remark after Section 3
  (`limsup_localCountSqIntegral_one_le`, `isEquidistributedModOne_of_tendsto_pairCorr_ge`,
  `isEquidistributedModOne_of_hasPPC`), Theorem 2 (`hasBetaPPC_of_small_scales`), and Theorem 4
  (`hasBetaPPC_of_lt`, `isEquidistributedModOne_of_hasBetaPPC`).
- **`Papers/arxiv_2112_11813/GcdSumBound.lean`** (Section 8): Fourier indicator coefficient GCD
  sum bound (`fourier_indicator_coeff_gcd_sum_bound`) and general $K^\eta$ GCD-sum bound
  (`gcd_sum_bound_of_pos`).
- **`Papers/arxiv_2112_11813/ProbabilisticPPC.lean`** (Section 5): binary van der Corput
  sequence dyadic grid and gap estimates (`vdcSeq`, `distInt_vdcSeq_ge`,
  `vdc_pairCorr_eq_zero_of_lt_half`), subsequence-sandwich interpolation criteria
  (`tendsto_of_subseq_sandwich`, `tendsto_zero_of_subseq_upper`), and Lemma 11
  (`almost_sure_ppc_vdc_error`, `exists_seq_ppc_vdc_error_distinct`).
- **`Papers/arxiv_2112_11813/MetricWeakPPC.lean`** (Sections 1.2, 8): Lemma 13 variance estimate
  (`integral_pairCorr_sub_mean_sq_le`) and Theorem 6 (`ae_hasBetaPPC_mul`,
  `ae_hasBetaPPC_mul_ae`).
- **`Papers/arxiv_2112_11813/HigherOrderEquivalence.lean`** (Section 9): monotonicity and
  comparison estimates (`higherCorrStar_mono`, `higherCorrStar_sub_higherCorr_mono`,
  `higherCorrStar_sub_higherCorr_cube_le`, `integral_higherCorrStar_symm_ge`, sharpness witness
  `integral_higherCorrStar_symm_lt_witness`) and Lemma 14 (`equivalent_k_correl_tfae`,
  `equivalent_k_correl_zero_tfae`).
- **`Papers/arxiv_2112_11813/HigherOrderReduction.lean`** (Sections 1.3, 9): Theorem 8 and
  Remark at $\beta = 0$ (`hasHigherBetaPPC_two_of_hasHigherBetaPPC`,
  `hasBetaPPC_of_hasHigherBetaPPC_self`, `hasHigherBetaPPC_pred_of_hasHigherBetaPPC`,
  `hasHigherBetaPPC_of_hasHigherBetaPPC_ge`, `hasBetaPPC_of_hasHigherBetaPPC_le`,
  `isEquidistributedModOne_of_hasHigherBetaPPC`) and Theorem 7
  (`hasHigherBetaPPC_zero_of_isEquidistributedModOne`, `hasBetaPPC_zero_of_hasHigherBetaPPC_zero`,
  `hasHigherBetaPPC_zero_iff_isEquidistributedModOne`).
- **`Papers/arxiv_2112_11813/Counterexamples.lean`** (Sections 1.1, 2, 5): van der Corput
  dilution and contraction identities (`dilutedSeq`, `pairCorr_dilutedSeq_mul`,
  `pairCorr_scale_eq`, `boundaryError_dilutedSeq_mul_le`), Theorem 3
  (`exists_seq_pairCorr_lt_and_not_isEquidistributedModOne`), and the $\beta = 0$ integral
  equivalence boundary witness (`integral_equivalence_zero_erratum_witness`).
- **`Papers/arxiv_2112_11813/BetaThreshold.lean`** (Sections 1.1, 7): threshold block
  expansion (`thresholdBlock`, `thresholdM`, `thresholdIndex`, `thresholdSeq`), Lemma 12
  (`card_filter_thresholdSeq_eq`), and Theorem 5 (`tendsto_pairCorr_thresholdSeq_beta`,
  `not_hasBetaPPC_thresholdSeq_of_ge`, `hasBetaPPC_thresholdSeq_of_lt`,
  `exists_seq_beta_threshold`).
- **`## Formalization Notes`**: statement discrepancies and notation notes for `arXiv:2112.11813`
  with compiling counterexamples and exact Lean resolutions.
