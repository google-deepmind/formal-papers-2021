# Expectation-Maximization Learning for Wireless Channel Modeling of Reconfigurable Intelligent Surfaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical channel model, Expectation-Maximization (EM) mixture approximation, and outage probability analysis from `arXiv:2103.13525v2` (`Lopez_Martinez_WCL2021-0814.tex`).

## Source & Attribution

- **Title**: *Expectation-Maximization Learning for Wireless Channel Modeling of Reconfigurable Intelligent Surfaces*
- **Author(s)**: José David Vega Sánchez, Luis Urquiza-Aguiar, Martha Cecilia Paredes Paredes, F. Javier López-Martínez
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2103.13525 (`arXiv:2103.13525v2`); arXiv cs.IT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

- **Kernel status**: Every declaration in `Papers.arxiv_2103_13525` is proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Coverage**: Formalizes all mathematical definitions, constructions, properties, and propositions in Sections II–III — Eqs. (1)–(5), Footnote 1, single-antenna phase cancellation vs. multi-antenna obstruction, compiled Eqs. (6)–(8) (the three-row `align` block in Section II-B), compiled Eq. (9) (`Lopez_Martinez_WCL2021-0814.tex:197-200`), compiled Eqs. (10)–(11) (`Lopez_Martinez_WCL2021-0814.tex:203-211`), Algorithm 1 (`Lopez_Martinez_WCL2021-0814.tex:219-244`), repaired Proposition 1 / compiled Eq. (12) (`Lopez_Martinez_WCL2021-0814.tex:248-255`), and compiled Eq. (13) (`Lopez_Martinez_WCL2021-0814.tex:259-261`) — together with the zero-mean von Mises phase-error distribution and ray power ratio $K_L = \Omega_L / \Omega_0$ of Section IV. Qualitative commentary (`Remark 1`, `Lopez_Martinez_WCL2021-0814.tex:214-216`) and Section IV's Monte Carlo simulation figures and MATLAB `NMSE` table (Figs. 1–2, Table 1) are empirical experiments rather than mathematical theorems.
- **Notation & modeling notes**: Following line 142 of the source, $\mathrm{sinc}(w) = \sin(\pi w)/(\pi w)$ is bridged to Mathlib's unnormalized `Real.sinc` via `risNormalizedSinc w := Real.sinc (Real.pi * w)`. In Eq. (4) (line 171), $A\beta_2 \mathbf{R}\mathbf{I}_N = A\beta_2 \mathbf{R}$ and $A\beta_1 \mathbf{R}\mathbf{I}_N = A\beta_1 \mathbf{R}$ (`risChannelCovMatrix`). Because the three-row `align` block in Section II-B (`Lopez_Martinez_WCL2021-0814.tex:183-187`) compiles as Eqs. (6)–(8), the subsequent numbered equations in Section III compile as Eqs. (9)–(13).
- **Statement discrepancies**: Minor formula discrepancies in `arXiv:2103.13525v2` — missing mixture weights $\omega_i$ in Proposition 1 / compiled Eq. (12) (`Lopez_Martinez_WCL2021-0814.tex:253`), the compiled Eq. (10) (`Lopez_Martinez_WCL2021-0814.tex:204`) denominator index typo, Algorithm 1's iterate/index/loop typos, and the $M \ge 2$ single-phase cancellation obstruction and $\mathbf{G}$ outer-transpose mismatch in Section II — are documented under `## Formalization Notes` below and disproved via compiling counterexamples in [`Errata.lean`](Papers/arxiv_2103_13525/Errata.lean).

## Formalization Notes

All line numbers and compiled equation numbers below refer to `Lopez_Martinez_WCL2021-0814.tex` (`arXiv:2103.13525v2`). Because the three-row `align` block in Section II-B (`Lopez_Martinez_WCL2021-0814.tex:183-187`) compiles as Eqs. (6)–(8), the subsequent equations in Section III compile as Eq. (9) (lines 197–200), Eq. (10) (lines 203–206), Eq. (11) (lines 208–211), Eq. (12) (Proposition 1, lines 248–255), and Eq. (13) (lines 259–261). Each formula discrepancy is paired with a compiling standard-Lean-axioms counterexample in [`Errata.lean`](Papers/arxiv_2103_13525/Errata.lean) and a repaired formalization in the corresponding module.

1. **Missing mixture weights in Proposition 1 / compiled Eq. (12)** (`Lopez_Martinez_WCL2021-0814.tex:248-255`, line 253, `arXiv:2103.13525v2`): The compiled formula writes $\mathrm{OP} = 1 - \sum_{i=1}^{2} \Gamma\bigl(m_i, \frac{m_i(2^{R_{\mathrm{th}}}-1)}{\Omega_i P_{\mathrm{T}}/\sigma_{\widetilde{w}}^2}\bigr)/\Gamma(m_i)$, omitting the mixture weights $\omega_i$ inside the sum. Integrating the two-component Nakagami-$m$ mixture PDF of compiled Eq. (9) against compiled Eq. (13) with $\sum_{i=1}^2 \omega_i = 1$ gives $1 - \sum_{i=1}^2 \omega_i \Gamma(\cdot)/\Gamma(m_i)$. Without $\omega_i$, `Papers.arxiv_2103_13525.erratum_eq12_literal_eq_neg_one` proves the literal formula equals $-1$ for all valid $(m, \Omega, P_{\mathrm{T}}, \sigma^2)$ and $R_{\mathrm{th}} \le 0$, and `Papers.arxiv_2103_13525.erratum_eq12_literal_pos_rate_neg` gives a strictly negative value at $R_{\mathrm{th}} = \log_2(3/2) > 0$. `nakagamiMixtureOP` and `proposition_1_outageProbability` in [`OutageProbability.lean`](Papers/arxiv_2103_13525/OutageProbability.lean) restore $\omega_i$ inside the sum.
2. **Responsibility denominator index in compiled Eq. (10) and Algorithm 1** (`Lopez_Martinez_WCL2021-0814.tex:204` and `230`, `arXiv:2103.13525v2`): The compiled denominator sums $\omega_l \phi_l(h_j; m_i, \Omega_i)$ with fixed $(m_i, \Omega_i)$ rather than $(m_l, \Omega_l)$ (and line 230 omits the iteration index $k$ on $\omega_l$). Because $\sum_{l=1}^2 \omega_l = 1$ and the $i$-th density cancels for $h_j > 0$, the literal ratio collapses identically to $\omega_i$ (`Papers.arxiv_2103_13525.erratum_eq10_literal_collapses_to_weight`) and disagrees with the Bayesian E-step posterior (`Papers.arxiv_2103_13525.erratum_eq10_literal_ne_posterior`). `emResponsibility` in [`EMMixture.lean`](Papers/arxiv_2103_13525/EMMixture.lean) uses `(m l)` and `(Ω l)` in the denominator.
3. **Auxiliary log-difference and indexing in compiled Eq. (11) and Algorithm 1** (`Lopez_Martinez_WCL2021-0814.tex:208-211`, `219-244`, lines `210`, `227`, `229`, `233`, `arXiv:2103.13525v2`):
   - Evaluating $\Delta_i^k$ at the previous iterate $\Omega_i^k$ instead of the updated $\Omega_i^{(k+1)}$ breaks Jensen's inequality $\Delta_i^k \ge 0$ and can yield $\Delta_i^k < 0$ and $m_i^{(k+1)} < 0$ (`Papers.arxiv_2103_13525.erratum_alg1_delta_and_shape_negative`).
   - Line 233 divides by $\sum_{l=1}^t \tau_{1l}^k$ rather than $\sum_{l=1}^t \tau_{il}^k$, distorting component $i = 2$ whenever the components have unequal responsibility mass (`Papers.arxiv_2103_13525.erratum_alg1_delta_second_component_denom_mismatch`).
   - Line 210 writes $x_j^2$ for $h_j^2$, line 229 uses `j < t` (omitting $j = t$), and line 227 writes the stopping condition `< \epsilon` as the `while`-loop continuation guard instead of its negation.
   - `emDelta`, `emShapeUpdate`, `emStep`, and `emRelTolStop` in [`EMMixture.lean`](Papers/arxiv_2103_13525/EMMixture.lean) evaluate `emDelta` at `Ω_next = emScaleUpdate τ h i` with denominator `∑ j, τ i j` and formalize `emRelTolStop` as the stopping predicate.
4. **Multi-antenna single-phase cancellation and matrix transpose in Section II** (`Lopez_Martinez_WCL2021-0814.tex:152`, `154`, `171`, `arXiv:2103.13525v2`):
   - Line 154 writes $\phi_n = \angle h_{\mathrm{sd}}^q - \angle g_{qn} - \angle h_{2n}$ (and $+\Theta_n$) for all $q \in \{1, \dots, M\}$ and $n \in \{1, \dots, N\}$. For $M \ge 2$, a single scalar phase $\phi_n$ cannot in general align phases for every transmit antenna $q$ simultaneously (`Papers.arxiv_2103_13525.erratum_multi_antenna_phase_alignment_obstruction`). In [`ChannelModel.lean`](Papers/arxiv_2103_13525/ChannelModel.lean), `risEffectiveRow` keeps $v \in \mathbb{C}^N$ general rather than assuming simultaneous multi-antenna cancellation, and `single_antenna_phase_cancellation` proves exact cancellation for $M = 1$.
   - Line 152 writes $\mathbf{G} = [\mathbf{g}_1, \dots, \mathbf{g}_M]^{\mathrm{T}} \in \mathbb{C}^{N \times M}$ while line 171 takes each $\mathbf{g}_q \in \mathbb{C}^N$; for column vectors $\mathbf{g}_q \in \mathbb{C}^{N \times 1}$, the outer transpose has shape $M \times N$ rather than $N \times M$. `ChannelModel.lean` models `G : Matrix (Fin N) (Fin M) ℂ` with columns $\mathbf{g}_1, \dots, \mathbf{g}_M$ without outer transpose.

## Source Correspondence

| Compiled TeX Item | Source Span | Lean Declaration(s) |
| :--- | :--- | :--- |
| Eqs. (1)–(3) & Footnote 1 (RIS signal, MRT, SNR) | `Lopez_Martinez_WCL2021-0814.tex:150-163` | `Papers.arxiv_2103_13525.risBasebandSignal`, `awgnNoiseLaw`, `mrtBeamformer`, `equivChannelMagnitude`, `single_antenna_phase_cancellation`, `instSNR` |
| Eqs. (4)–(5) (Correlated Rayleigh & sinc covariance) | `Lopez_Martinez_WCL2021-0814.tex:170-178` | `Papers.arxiv_2103_13525.risSpatialCorrelation`, `posSemidef_risSpatialCorrelation`, `risChannelCovMatrix`, `directChannelLaw`, `risToDestChannelLaw`, `srcToRisColumnLaw` |
| Compiled Eqs. (6)–(8) (Generalized ray-based fading) | `Lopez_Martinez_WCL2021-0814.tex:183-188` | `Papers.arxiv_2103_13525.rayBasedChannelCoeff`, `rayBasedPhaseLaw`, `diffuseRayleighLaw`, `diffuseRayleighLaw_map_norm` |
| Compiled Eq. (9) (Nakagami-$m$ mixture PDF) | `Lopez_Martinez_WCL2021-0814.tex:197-200` | `Papers.arxiv_2103_13525.nakagamiTermPDF`, `nakagamiMixturePDF`, `nakagamiMixtureMeasure`, `cdf_nakagamiMixtureMeasure_eq` |
| Compiled Eqs. (10)–(11) & Algorithm 1 (EM updates) | `Lopez_Martinez_WCL2021-0814.tex:203-244` | `Papers.arxiv_2103_13525.emResponsibility`, `emWeightUpdate`, `emScaleUpdate`, `emDelta`, `emShapeUpdate`, `emStep`, `emIterate`, `emRelTolStop` |
| **Proposition 1** / compiled Eq. (12) (Mixture OP, repaired) | `Lopez_Martinez_WCL2021-0814.tex:248-255` | `Papers.arxiv_2103_13525.nakagamiMixtureOP`, `Papers.arxiv_2103_13525.proposition_1_outageProbability` |
| Compiled Eq. (13) (Outage event & CDF) | `Lopez_Martinez_WCL2021-0814.tex:259-261` | `Papers.arxiv_2103_13525.achievableRate`, `outageThreshold`, `outageProb`, `outage_event_iff`, `outageProb_eq_cdf` |
| Section IV (Von Mises phase noise & $K_L = \Omega_L/\Omega_0$) | `Lopez_Martinez_WCL2021-0814.tex:273,299` | `Papers.arxiv_2103_13525.phaseErrorLaw`, `specularPower`, `rayPowerRatio`, `specularPower_geom_amplitudes` |

## Module Map

| Module | Contents |
| :--- | :--- |
| [`ChannelModel.lean`](Papers/arxiv_2103_13525/ChannelModel.lean) | Section II RIS baseband signal and AWGN law (Eq. (1)), Footnote 1, single-antenna phase cancellation, MRT optimality (Eq. (2)), SNR (Eq. (3)), 3D isotropic normalized-sinc spatial correlation PSD proof & Rayleigh laws (Eqs. (4)–(5)), generalized ray-based fading (compiled Eqs. (6)–(8)), specular power ratio $K_L$, and von Mises phase noise |
| [`EMMixture.lean`](Papers/arxiv_2103_13525/EMMixture.lean) | Section III-A two-component Nakagami-$m$ mixture PDF/measure (compiled Eq. (9)), `NullSingletonClass`, CDF, and EM E-step/M-step updates (compiled Eqs. (10)–(11), Algorithm 1) with simplex, positivity, and Jensen `Δ_i ≥ 0` invariants |
| [`OutageProbability.lean`](Papers/arxiv_2103_13525/OutageProbability.lean) | Section III-B outage event equivalence and CDF reduction (compiled Eq. (13)), repaired Proposition 1 (compiled Eq. (12)), bounds/monotonicity/asymptotic limits, and joint non-degenerate witness |
| [`Errata.lean`](Papers/arxiv_2103_13525/Errata.lean) | Compiling counterexamples for verbatim Proposition 1 / compiled Eq. (12), compiled Eq. (10), Algorithm 1 line 233, and line 154 $M \ge 2$ phase-cancellation formulas |

## Canonical Upstream Carriers

- Complex proper Gaussian channel distributions: `TauCeti.Probability.properComplexGaussianMeasure`
- Von Mises phase-error distribution and circular Fourier moments: `TauCeti.Probability.vonMisesMeasure`, `AddCircle.haarAddCircle`, `fourier`
- Nakagami-$m$ distribution, PDF, and regularized Gamma CDF: `TauCeti.Probability.nakagamiMeasure`, `nakagamiPDFReal`, `cdf_nakagamiMeasure_eq`, `TauCeti.regularizedGamma`
- Finite mixture densities and probability measures: `ProbabilityTheory.mixtureDensity`, `ProbabilityTheory.mixtureMeasure`, `isProbabilityMeasure_mixtureMeasure`
- Upper incomplete Gamma function and regularized complement identities: `Real.upperIncompleteGamma`, `Real.regularizedUpperGamma`
- Spherical Bochner / Kirchhoff fundamental solution kernel (for 3D isotropic $\mathrm{sinc}$ positive semidefiniteness): `MeasureTheory.waveFundSolMeasure`, `waveFundSolFourier_eq_mul_sinc`
