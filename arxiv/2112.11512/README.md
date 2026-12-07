# Performance Analysis of IOS-Assisted NOMA System with Channel Correlation and Phase Errors (`arXiv:2112.11512v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tianxiong Wang, Mihai-Alin Badiu, Gaojie Chen, and Justin P. Coon,
*Performance Analysis of IOS-Assisted NOMA System with Channel Correlation and Phase Errors*
(`arXiv:2112.11512v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Scope

Every compiled mathematical definition, proposition, lemma, corollary, and analytical remark in
Sections II–V and Appendices A–G of `irs.tex` (`arXiv:2112.11512v2`)
is formalized inside `namespace Papers.arxiv_2112_11512` on canonical probability, complex
Gaussian, elliptic integral, and modified Bessel carriers, together with concrete Section VI
simulation-parameter non-vacuity and NOMA-versus-OMA crossover witnesses. Section VI Monte Carlo
plots and Section VII prose conclusions carry no additional mathematical theorems beyond the
formalized formulas and crossover bounds.

Four compiled source discrepancies in `arXiv:2112.11512v2` (Eq. (17b), Section II-B.4 quantization
support, Corollary 2 strict `<` boundary cases, and Remark 6 / Appendix F uniform-phase asymptotic
equivalence) are documented with formal counterexamples, disproofs, and sharp repairs in
[Formalization Notes](#formalization-notes). Because no downstream proposition or corollary depends on Remark 6, all
seven propositions, four corollaries, and Lemma 1 are proved end-to-end on the paper's concrete
correlated/uncorrelated finite-$N$ Gaussian laws and infinite-horizon projective-limit process
laws.

## Formalization Notes

- **Eq. (17b) (`irs.tex:261`, `arXiv:2112.11512v2`)**: Printed
  $\bar{\psi}_n = -\arg(r_n) - \arg(g_n)$ is suboptimal (`errata_eq17b_printed_psi_suboptimal`);
  repaired to $-\arg(r_n) - \arg(h_n)$ (`rawSINR_R_le_optimalPhase`).
- **Section II-B.4 (`irs.tex:271`, `arXiv:2112.11512v2`)**: Discrete
  two-point support $\{-\pi/2^b, \pi/2^b\}$ yields strictly smaller cosine moment than Eq. (33)
  (`errata_quantization_twoPoint_lt_sinc`); repaired to the continuous interval $[-\pi/2^b, \pi/2^b]$
  (`isSymmetricPhaseMeasure_quantization`).
- **Corollary 2 (`irs.tex:413`, `arXiv:2112.11512v2`)**: Strict
  upper bound `<` fails with equality at $N = 1$ (`errata_cor2_twoUserLaw_gainT_eq_of_N_eq_one`)
  and $\epsilon_t = 0$ (`errata_cor2_twoUserLaw_gainT_eq_of_uniformPhase`); repaired to $\le$
  unconditionally (`cor2_twoUserLaw_gainT_bounds`) and $<$ under $N \ge 2$, $l, w, \lambda > 0$,
  $\epsilon_t \ne 0$ (`cor2_twoUserLaw_gainT_lt`).
- **Remark 6 (`irs.tex:657–661`; Appendix F,
  `irs.tex:1107`, `arXiv:2112.11512v2`)**: The compiled remark
  asserts that Eq. (60) of Proposition 5 ($R_t \sim R_t^*$ as $N \to \infty$) does not hold when
  phase errors are uniformly distributed over $[-\pi, \pi)$ ($\epsilon_t = 0$). Refuted under
  standard Lean axioms across all four channel laws by
  `Papers.arxiv_2112_11512.errata_remark6_uniformPhase_twoUserLaw_rateT_asymp_rateTUpperBound`,
  `Papers.arxiv_2112_11512.errata_remark6_uniformPhase_uncorrTwoUserLaw_rateT_asymp_rateTUpperBound`,
  `Papers.arxiv_2112_11512.errata_remark6_uniformPhase_twoUserProcessLaw_rateT_asymp_rateTUpperBound`,
  and
  `Papers.arxiv_2112_11512.errata_remark6_uniformPhase_uncorrTwoUserProcessLaw_rateT_asymp_rateTUpperBound`,
  with concrete Section VI standing-hypothesis non-vacuity witness
  `Papers.arxiv_2112_11512.errata_remark6_uniformPhase_section6_witness` (see
  [Formalization Notes](#formalization-notes) §4 alongside the true uniform-phase separations
  $\mathrm{Var}[H_t]/\mathbb{E}[H_t]^2 \ge 1 - 4/N \not\to 0$, $R_t \not\sim R_t^+$, and
  $R_t^* - R_t \ge 1/2400 \not\to 0$). No downstream propositions or corollaries depend on Remark 6
  (zero results omitted).

All line references below refer to the compiled source file `irs.tex`
of Tianxiong Wang, Mihai-Alin Badiu, Gaojie Chen, and Justin P. Coon, *Performance Analysis of
IOS-Assisted NOMA System with Channel Correlation and Phase Errors* (`arXiv:2112.11512v2`). All
counterexamples, disproofs, and repaired statements below are proved under standard Lean axioms.

### 1. Eq. (17b): Reflecting-mode optimal co-phasing formula (`irs.tex:261`)

- **Compiled statement**: Section II-B.4 Eq. (17b) (`irs.tex:261`)
  prints the optimal reflecting phase shift as
  $$\bar{\psi}_n = -\arg(r_n) - \arg(g_n), \quad n \in \{1, \dots, N\},$$
  using $\arg(g_n)$ (the IOS-to-user-$T$ channel) instead of $\arg(h_n)$ (the TX-to-IOS channel)
  in the reflecting cascaded channel $\mathbf{r}^T \mathbf{\Psi} \mathbf{h}$ of Eq. (16)
  (`irs.tex:252`).
- **Counterexample**: `Papers.arxiv_2112_11512.errata_eq17b_printed_psi_suboptimal` (in
  `SystemModel.lean`) constructs valid passive IOS ($\alpha = 4/5$, $\beta = 3/5$) and NOMA power
  ($q_t = 3/5$, $q_r = 4/5$) parameters with $N = 2$ and unit-modulus channels
  $\mathbf{r} = \mathbf{g} = [1, 1]^T$, $\mathbf{h} = [1, j]^T$, proving that the printed phase
  `printedReflPhase (r n) (g n)` achieves strictly smaller User $R$ SINR $\gamma_r$ than true
  co-phasing.
- **Repair**: Setting $\bar{\psi}_n = -\arg(r_n) - \arg(h_n)$ (`optimalPhase (r n) (h n)`)
  maximizes $\gamma_r$ (`Papers.arxiv_2112_11512.rawSINR_R_le_optimalPhase`) and yields the
  composite gain $H_r = \left|\sum_{n=1}^N |r_n| |h_n| e^{j \phi_n^r}\right|^2$ in Eq. (20)
  (`Papers.arxiv_2112_11512.norm_sq_cascadedChannel_realisticPhase`).

### 2. Section II-B.4: Phase quantization error support (`irs.tex:271`)

- **Compiled statement**: Section II-B.4 (`irs.tex:271`) states
  that $b$-bit phase quantization errors are modeled as i.i.d. random variables uniformly
  distributed over the discrete two-point set $\{-\frac{\pi}{2^b}, \frac{\pi}{2^b}\}$. However,
  Proposition 2 Eq. (33) (`irs.tex:385`) and Remark 5 (`irs.tex:567`) evaluate the cosine moment
  as $\epsilon_t = \frac{2^b \sin(\pi / 2^b)}{\pi}$, which is the expectation under the continuous
  uniform distribution on the interval $[-\frac{\pi}{2^b}, \frac{\pi}{2^b}]$.
- **Counterexample**: `Papers.arxiv_2112_11512.errata_quantization_twoPoint_lt_sinc` (in
  `SystemModel.lean`) proves that for every $b \ge 1$, the discrete two-point uniform law on
  $\{-\pi/2^b, \pi/2^b\}$ has cosine moment
  `twoPointQuantizationPhaseFactor b = cos(π / 2^b)`, which is strictly smaller than
  `quantizationPhaseFactor b = 2^b sin(π / 2^b) / π`.
- **Repair**: Modeling $b$-bit quantization phase errors as continuous uniform on
  $[-\pi/2^b, \pi/2^b]$ (`quantizationSinglePhaseMeasure b`) yields the exact Eq. (33) moment
  (`Papers.arxiv_2112_11512.isSymmetricPhaseMeasure_quantization`,
  `Papers.arxiv_2112_11512.prop2_twoUserLaw_rateT_le_upperBound_quantization`).

### 3. Corollary 2: Strict upper inequality boundary cases (`irs.tex:413`)

- **Compiled statement**: Section III-A Corollary 2 (`irs.tex:413`)
  states (writing $H_1$ for $H_t$)
  $$N + \frac{\pi^2 N (N - 1)}{16} \epsilon_t^2 \le \mathbb{E}[H_t] < N + N (N - 1) \epsilon_t^2$$
  without excluding $N = 1$ or uniform phase errors ($\epsilon_t = 0$).
- **Counterexamples**: On `twoUserLaw` (in `GaussianChannelRates.lean`):
  - `Papers.arxiv_2112_11512.errata_cor2_twoUserLaw_gainT_eq_of_N_eq_one` proves that when
    $N = 1$, both sides equal $1$, so the strict inequality `<` fails.
  - `Papers.arxiv_2112_11512.errata_cor2_twoUserLaw_gainT_eq_of_uniformPhase` proves that when
    phase errors are uniform ($\epsilon_t = 0$), both sides equal $N$ for every $N$, so the strict
    inequality `<` fails.
- **Repair**: The non-strict upper inequality $\mathbb{E}[H_t] \le N + N (N - 1) \epsilon_t^2$
  holds unconditionally (`Papers.arxiv_2112_11512.cor2_twoUserLaw_gainT_bounds`), and the strict
  inequality $\mathbb{E}[H_t] < N + N (N - 1) \epsilon_t^2$ holds whenever $N \ge 2$,
  $l, w, \lambda > 0$, and $\epsilon_t \ne 0$
  (`Papers.arxiv_2112_11512.cor2_twoUserLaw_gainT_lt`).

### 4. Remark 6 and Appendix F: Asymptotic equivalence $R_t \sim R_t^*$ under uniform phase errors (`irs.tex:657–661`, `1107`)

- **Compiled statement**: Section IV-C Remark 6 (`irs.tex:657–661`) and Appendix F (`irs.tex:1107`) state that
  Eq. (60) of Proposition 5 ($R_t \sim R_t^*$ as $N \to \infty$) does not hold when phase errors
  are uniformly distributed over $[-\pi, \pi)$ ($\epsilon_t = 0$), reasoning that the sufficient
  relative-variance condition $\mathrm{Var}[H_t] / \mathbb{E}[H_t]^2 \to 0$ (Eq. (F.3)) fails.
- **Disproofs and standing-hypothesis witness**: Although Appendix F's relative-variance condition
  indeed fails ($\mathrm{Var}[H_t] / \mathbb{E}[H_t]^2 \ge 1 - 4/N \not\to 0$,
  `Papers.arxiv_2112_11512.appendixF_uniformPhase_relVar_twoUserLaw_not_tendsto_zero`), the
  large-array approximation equivalence $R_t \sim R_t^+$ fails because $R_t^+ = 0$ while $R_t > 0$
  (`Papers.arxiv_2112_11512.remark6_uniformPhase_rateT_not_asymp_rateTLargeArray`), and the
  additive Jensen gap stays bounded away from zero ($R_t^* - R_t \ge 1 / 2400 \not\to 0$,
  `Papers.arxiv_2112_11512.remark6_uniformPhase_twoUserLaw_additive_gap_not_tendsto_zero`), the
  ratio equivalence $R_t \sim R_t^*$ **still holds unconditionally** at $\epsilon_t = 0$ across
  all four channel laws (in `UniformPhaseRateEquivalence.lean`):
  - `Papers.arxiv_2112_11512.errata_remark6_uniformPhase_twoUserLaw_rateT_asymp_rateTUpperBound`
  - `Papers.arxiv_2112_11512.errata_remark6_uniformPhase_uncorrTwoUserLaw_rateT_asymp_rateTUpperBound`
  - `Papers.arxiv_2112_11512.errata_remark6_uniformPhase_twoUserProcessLaw_rateT_asymp_rateTUpperBound`
  - `Papers.arxiv_2112_11512.errata_remark6_uniformPhase_uncorrTwoUserProcessLaw_rateT_asymp_rateTUpperBound`

  Joint satisfiability of all standing IOS/NOMA hypotheses with uniform phase errors and
  $R_t \sim R_t^*$ is witnessed under the Section VI-A simulation setup by
  `Papers.arxiv_2112_11512.errata_remark6_uniformPhase_section6_witness`. Because both $R_t$ and
  $R_t^* = \log_2(1 + \gamma_0 q_t^2 \eta_t \alpha^2 N)$ grow logarithmically like $\log_2(N)$
  while their additive difference remains $O(1)$, the ratio $R_t / R_t^* \to 1$ even though the
  sufficient condition in Eq. (F.3) fails. No downstream proposition or corollary in the paper
  depends on Remark 6.

## Module Map

Root import: `Papers.arxiv_2112_11512` (`Papers/arxiv_2112_11512.lean`).

| Module | Contents & Source Correspondence |
| :--- | :--- |
| `SystemModel.lean` | Section II: planar IOS coordinates, 3D isotropic sinc correlation matrix $\mathbf{R}$, path loss, NOMA/OMA signal and SINR models, optimal co-phasing (with Eq. (17b) counterexample and repair), von Mises and $b$-bit quantization phase-error laws (with Section II-B.4 counterexample and repair), composite gains $H_t, H_r$, and achievable rates. |
| `EnvelopeCorrelation.lean` | Section III-A & Appendices A–C: bivariate Rayleigh envelope correlation `prop1_envelope_corr` (Proposition 1), `cor1_envelope_corr_bounds` (Corollary 1), monotonicity/continuity of $f(x) = (\frac{x}{2}-\frac{1}{2})K(x)+E(x)$, envelope correlation matrix $\bar{\mathbf{R}}$, and closed-form rate upper bounds. |
| `RateAnalysis.lean` | Sections III, V, VI & Appendices C, G: composite gain expectation $\mathbb{E}[H_u]$, Proposition 2, Remarks 1–3, Corollaries 2–3, user-$R$ large-SNR limit and finite-SNR Jensen upper bound $R_r^*$, four-user NOMA rates (Proposition 7, Remarks 9–10), and Section VI setup witnesses. |
| `SpatialChannelLaws.lean` | Canonical proper complex Gaussian fading laws `fadingLaw`, symmetric phase-error laws `IsSymmetricPhaseMeasure`, concrete joint laws `twoUserLaw`, `uncorrTwoUserLaw`, `fourUserLaw`, and Kolmogorov projective-limit process laws `twoUserProcessLaw`, `uncorrTwoUserProcessLaw`. |
| `ChannelHardening.lean` | Section IV-A & Appendix D: planar sinc-correlation decay, Cacoullos' variance lemma (Lemma 1), Proposition 3 channel hardening, Remark 4 correlation invariance, and scaled fourth/sixth-moment variance bounds. |
| `LargeArrayRates.lean` | Section IV-B & Section VI-C: deterministic large-array rate approximations $R_t^+, R_r^+$, quantization bit gain $R_b \sim f(b)$ and von Mises monotonicity (Remark 5), OMA large-array benchmark (Corollary 4), and NOMA-versus-OMA crossover analysis ($d_r = 6, 15\,\mathrm{m}$). |
| `AsymptoticEquivalence.lean` | Section IV-C & Appendices E–F: abstract asymptotic rate equivalence engines for Propositions 4–6 and Remarks 7–8. |
| `GaussianChannelMoments.lean` | Concrete process gains, measure-preserving finite-dimensional projections, and exact second/fourth/sixth moment identities on Gaussian channel laws. |
| `GaussianChannelRates.lean` | End-to-end finite-$N$ rate bounds, high-SNR limits, Corollary 2 strict-inequality counterexamples (`errata_cor2_twoUserLaw_gainT_eq_of_N_eq_one`, `errata_cor2_twoUserLaw_gainT_eq_of_uniformPhase`) and sharp repair (`cor2_twoUserLaw_gainT_lt`), Proposition 7, Remarks 9–10, and Section VI joint witness (`section6_joint_nonvacuity_witness`). |
| `GaussianChannelAsymptotics.lean` | End-to-end planar channel hardening (`prop3_*`), large-array rate equivalences (`prop5_*`, `prop6_*`), and user-$R$ / OMA limits (`remark7_*`, `remark8_*`) on finite-$N$ and infinite-horizon process laws. |
| `UniformPhaseAsymptotics.lean` | Uniform-phase ($\epsilon_t = 0$) Fourier orthogonality, relative variance lower bound $\mathrm{Var}[H_t]/\mathbb{E}[H_t]^2 \ge 1 - 4/N \not\to 0$ (Appendix F), $R_t \not\sim R_t^+$, and 2D Gaussian-characteristic Laplace transform identity. |
| `UniformPhaseGap.lean` | Uniform-phase ($\epsilon_t = 0$) persistent positive additive Jensen gap $R_t^* - R_t \ge 1/2400 \not\to 0$ across all four channel laws. |
| `UniformPhaseRateEquivalence.lean` | Remark 6 / Appendix F disproof proving $R_t \sim R_t^*$ unconditionally at $\epsilon_t = 0$ across all four channel laws (`errata_remark6_uniformPhase_*`), with Section VI standing-hypothesis non-vacuity witness (`errata_remark6_uniformPhase_section6_witness`). |

## Source & Attribution

- **Title**: *Performance Analysis of IOS-Assisted NOMA System with Channel Correlation and Phase Errors*
- **Author(s)**: Tianxiong Wang, Mihai-Alin Badiu, Gaojie Chen, Justin P. Coon
- **Copyright**: Copyright © 2021 Tianxiong Wang, Mihai-Alin Badiu, Gaojie Chen, Justin P. Coon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.11512 (`arXiv:2112.11512v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
