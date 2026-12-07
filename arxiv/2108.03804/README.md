# Binomial Line Processes: Distance Distributions (`arXiv:2108.03804v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Gourab Ghatak, *"Binomial Line Processes: Distance Distributions"* (`arXiv:2108.03804v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Gourab Ghatak, *"Binomial Line Processes: Distance Distributions"* (`arXiv:2108.03804v2`), together with the exact repairs and compiling counterexamples in `Papers/arxiv_2108_03804/`.

### 1. Domain-Band Area Formula for Negative $x_t$ and Full-Cylinder Saturation (Theorem 1)

- **Source location**: `main.tex`, Section II-B, Theorem 1 (lines 304–326).
- **Note**:
  1. In the piecewise display for $\mathcal{A}_D(x_t, t)$, the case guards use $|x_t|$ (`|x_t| + t \le R`, `|x_t| - t \le R`, `|x_t| - t \ge R`), whereas the algebraic expressions inside the second and third branches write un-absoluted $x_t$ in $x_t \sqrt{1 - ((R \mp t)/x_t)^2}$ and $\arccos((R \mp t)/x_t)$. Because the domain band is reflection-symmetric under $x_t \mapsto -x_t$ (via $\theta \mapsto \pi - \theta$), replacing $|x_t|$ by $x_t$ flips the sign of the square-root term and reflects the $\arccos$ arguments when $x_t < 0$.
  2. When $t - |x_t| > R$ (with $R > 0$ and $t \ge 0$), the disk $\mathcal{B}((x_t, 0), t)$ contains the entire generating disk $\mathcal{B}((0, 0), R)$, so every line in $\mathcal{D}_R = [0, \pi) \times [-R, R]$ intersects $\mathcal{B}((x_t, 0), t)$ and the band area saturates at $2\pi R$. The printed piecewise display omits this fourth regime and falls into the second branch ($|x_t| - t \le R$), where $(R - t)/|x_t| < -1$ exits $[-1, 1]$ (or $(R - t)/x_t$ at $x_t = 0, t = 2, R = 1$ is division by zero in $\mathbb{R}$, while Lean's `div_zero` totalization evaluates `printedBlpDomainAreaRaw 1 0 2` to $3\pi \ne 2\pi$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2108_03804.volume_real_blpDomainBand_ne_printed_of_neg_xt` (`DomainBands.lean`): at $R = 1, x_t = -1, t = 1$, the true Lebesgue area of `blpDomainBand 1 (-1) 1` is $2(\pi - 1) > 0$, whereas the literal printed expression `printedBlpDomainAreaRaw 1 (-1) 1` evaluates to $2(\pi + 1) > 2\pi$.
  - `Papers.arxiv_2108_03804.volume_real_blpDomainBand_ne_printed_of_large_t` (`DomainBands.lean`): at $R = 1, x_t = 0, t = 2$, the true Lebesgue area saturates at $2\pi$ while Lean's `div_zero` evaluation gives `printedBlpDomainAreaRaw 1 0 2 = 3\pi`, and at $R = 1, x_t = 1, t = 3$, $(R - t)/x_t = -2 \notin [-1, 1]$.
  - `Papers.arxiv_2108_03804.blpDomainArea` and `Papers.arxiv_2108_03804.volume_real_blpDomainBand` (`DomainBands.lean`) use $|x_t|$ throughout and include the saturation branch $t - |x_t| > R$, recovering the printed formula identically when $x_t \ge 0$ and $t - x_t \le R$ (`volume_real_blpDomainBand_of_nonneg`).

### 2. Omitted Line Intensity $\lambda$ in PLP Hitting-Count Parameter (Corollary 2)

- **Source location**: `main.tex`, Section II-B, Corollary 2 (lines 290–292).
- **Note**: The first sentence states that the number of lines of a PLP intersecting $\mathcal{B}((0, x_t), t)$ is Poisson distributed with parameter $2\pi t$, while the second sentence writes the void probability $\exp(-2\pi\lambda t)$ with line intensity $\lambda$. For a PLP of intensity $\lambda \ge 0$, the Poisson parameter is $2\pi\lambda t$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2108_03804.plp_hittingCount_not_hasLaw_two_pi_t_of_lam_two` (`PointProcess.lean`): at $\lambda = 2, x_t = 0, t = 1$, the hitting count has law $\mathrm{Po}(4\pi)$ rather than $\mathrm{Po}(2\pi)$.
  - `Papers.arxiv_2108_03804.plp_hittingCount_hasLaw_poisson` (`PointProcess.lean`) proves the $\mathrm{Po}(2\pi\lambda t)$ law for all $\lambda \ge 0$, with unit-intensity specialization `plp_hittingCount_hasLaw_poisson_unit` at $\lambda = 1$.

### 3. Section III Integration Limits, Intensity Notation, Binomial Coefficient, and Boundary-Chord Factor (Theorem 2)

- **Source location**: `main.tex`, Section III, Theorem 2 and proof (lines 417–471).
- **Note**:
  1. **Lower clipping limit on $[-R, R]$ (lines 417–418)**: The radial limits are printed as $r'_1(\theta) = \max(0, \min(R, r_1(\theta)))$ and $r'_2(\theta) = \max(0, \min(R, r_2(\theta)))$, clipping at $0$ instead of $-R$ and dropping the negative-$r$ half $[-R, 0)$ of the generating cylinder $\mathcal{D}_R = [0, \pi) \times [-R, R]$.
  2. **Intensity symbol (lines 432, 466, 469)**: The 1D Cox intensity is introduced as $\lambda$ (line 410) and used as $\lambda$ in $\mathcal{P}_C$ (line 437), but written $\lambda_B$ in $\mathcal{T}$ and its derivation.
  3. **Omitted binomial coefficient $\binom{n_B - 1}{n}$ (lines 427, 468–469)**: When conditioning on $n \in \{0, \dots, n_B - 1\}$ of the $n_B - 1$ non-tagged lines falling inside the domain band, the sum omits the binomial factor $\binom{n_B - 1}{n}$, replacing $\left(\frac{\mathcal{T} + 2\pi R - \mathcal{A}_D}{2\pi R}\right)^{n_B - 1}$ with a finite geometric-series ratio.
  4. **Spurious boundary-chord factor $\mathcal{P}_C(x_t, t)$ (lines 426–428, 436–438, 461–463)**: Conditioning on the zero-probability event that the nearest BLCP point lies at exact distance $t$ introduces a factor $\mathcal{P}_C(x_t, t)$ with $1/\mathcal{A}_D(x_t, t)$ outside the $\phi$-integral. As $t \to 0^+$ (for $|x_t| < R$), $\mathcal{P}_C(x_t, t) \sim 1/(2t) \to +\infty$, making the printed expression $1 - \mathcal{P}_C(x_t, t) \cdot (\dots)$ strictly negative for small $t > 0$. By the Cox void-probability formula over all $n_B$ i.i.d. lines, the exact void probability is $\left(\frac{\mathcal{T}(R, \lambda, x_t, t) + 2\pi R - \mathcal{A}_D(R, x_t, t)}{2\pi R}\right)^{n_B}$ and the exact CDF for $t \ge 0$ is $1$ minus this quantity.
- **Counterexample and formalization**:
  - `Papers.arxiv_2108_03804.printedBandChordIntegral_ne_blcpBandChordIntegral` (`CoxDistribution.lean`): at $R = 1, \lambda = 1, x_t = 0, t = 1$, `printedBandChordIntegral 1 1 0 1 < blcpBandChordIntegral 1 1 0 1`.
  - `Papers.arxiv_2108_03804.printedGeometricSum_two_lt_binomial` and `Papers.arxiv_2108_03804.printedNonTaggedSum_three_lt_binomial` (`CoxDistribution.lean`): at $n_B = 3, R = 1, \lambda = 1, x_t = 0, t = 1/2$, omitting $\binom{2}{1} = 2$ strictly underestimates the true binomial conditioning sum.
  - `Papers.arxiv_2108_03804.printedBlcpCdf_neg_example` (`CoxDistribution.lean`): at $n_B = 2, R = 1, \lambda = 1, x_t = 0, t = 1/6$, $\mathcal{P}_C \ge 2$ and `printedBlcpCdf 2 1 1 0 (1 / 6) < 0`.
  - `Papers.arxiv_2108_03804.clippedLowerR`, `clippedUpperR`, `blcpBandChordIntegral`, and `blcp_binomial_conditioning_sum` (`CoxProcess.lean`), together with `blcp_voidProb_testDisk`, `blcp_sphericalContact_testDisk`, and `cdf_nearestBlcpDist_eq` (`CoxDistribution.lean`), formalize the exact formulas.

## Source & Attribution

- **Title**: *Binomial Line Processes: Distance Distributions*
- **Author(s)**: Gourab Ghatak
- **Copyright**: Copyright © 2021 Gourab Ghatak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.03804 (`arXiv:2108.03804v2`); arXiv physics.soc-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Axioms**: Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Mathematical scope**: All compiled definitions, lemmas, propositions, corollaries, and theorems in `main.tex` (`arXiv:2108.03804v2`) are formalized in `namespace Papers.arxiv_2108_03804`. Empirical figures and Monte Carlo simulation plots (Figs. 1, 2, 7, 9) are visual illustrations rather than formal theorems, whereas geometric diagrams defining objects and proof regions (Figs. 3, 4, 5, 6, 8) are incorporated into the definitions and proofs.
- **Amended statement discrepancies**: Several printed expressions in `arXiv:2108.03804v2` (Theorem 1's domain-band area for negative $x_t$ and for full-cylinder saturation $t - |x_t| > R$, Corollary 2's omitted $\lambda$ factor in the Poisson hitting-count parameter, and Theorem 2's integration limits, intensity symbol, omitted binomial coefficient $\binom{n_B - 1}{n}$, and boundary-chord factor $\mathcal{P}_C$) have precise formalization notes and Lean counterexamples documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2108_03804.lean`](Papers/arxiv_2108_03804/) — root export importing all paper modules.
- [`Papers/arxiv_2108_03804/PlanarLine.lean`](Papers/arxiv_2108_03804/PlanarLine.lean) — 1-dimensional affine lines in `EuclideanSpace ℝ (Fin 2)` (`PlanarLine`), canonical Hesse normal coordinates on $[0, \pi) \times \mathbb{R}$, Borel measurable embedding structure (`measurableEmbedding_planarLineToCylinder`), and isometric arc-length parametrization (`lineParam`).
- [`Papers/arxiv_2108_03804/DiskChords.lean`](Papers/arxiv_2108_03804/DiskChords.lean) — line–disk hitting criteria (`hesseLine_inter_testDisk_nonempty_iff`), perpendicular distance (`infDist_hesseLine`), intersection abscissas and ordinates (`abscissaPlus`, `abscissaMinus`), chord lengths (`chordLength`, `volume_preimage_lineParam_testDisk`), and boundary-anchored chords (`diskBoundaryPoint`, `boundaryLineOffset`, `chordLength_boundaryLineOffset`).
- [`Papers/arxiv_2108_03804/DomainBands.lean`](Papers/arxiv_2108_03804/DomainBands.lean) — unclipped PLP domain-band area (`volume_real_plpDomainBand`, Corollary 1), critical clipping angles (`theta11`, `theta12`, `theta21`, `theta22`), exact clipped BLP domain-band area across all four geometric regimes (`blpDomainArea`, `volume_real_blpDomainBand`, Theorem 1), nonnegative-$x_t$ specialization (`volume_real_blpDomainBand_of_nonneg`), and counterexamples (`volume_real_blpDomainBand_ne_printed_of_neg_xt`, `volume_real_blpDomainBand_ne_printed_of_large_t`).
- [`Papers/arxiv_2108_03804/PointProcess.lean`](Papers/arxiv_2108_03804/PointProcess.lean) — stationary PLP hitting-count law (`plp_hittingCount_hasLaw_poisson`, `plp_hittingCount_hasLaw_poisson_unit`) and void probability (`plp_voidProb_closedBall`, Corollary 2), Binomial Line Process characterization (`IsBinomialLineProcess`, `isBinomialLineProcess_iff_isBinomialPointProcess`, Definition 1) and canonical almost-surely simple realization (`canonicalBlpMeasure`, `canonicalBlp`, `ae_pairwise_hesseLine_ne_canonicalBlp`), isotropic BLP void probability (`blp_voidProb_closedBall_norm`, `blp_voidProb_closedBall`, Corollary 3), and nearest-line distance CDF (`cdf_nearestLineDist_eq`, `cdf_nearestLineDist_of_neg`, Lemma 1).
- [`Papers/arxiv_2108_03804/CoxProcess.lean`](Papers/arxiv_2108_03804/CoxProcess.lean) — directed Binomial Line Cox Process characterization (`IsBinomialLineCoxProcess`) and canonical 1D-PPP superposition realization (`canonicalBlcpMeasure`, `canonicalBlcpProcess`, `isBinomialLineCoxProcess_canonicalBlcp`), repaired clipping limits (`clippedLowerR`, `clippedUpperR`), domain-band chord Laplace integral (`blcpBandChordIntegral`, `blcpBandChordIntegral_eq_iteratedIntegral`), and binomial conditioning identity (`blcp_binomial_conditioning_sum`).
- [`Papers/arxiv_2108_03804/CoxDistribution.lean`](Papers/arxiv_2108_03804/CoxDistribution.lean) — exact BLCP void probability (`blcp_voidProb_testDisk`), spherical contact distribution (`blcp_sphericalContact_testDisk`), nearest-point distance CDF (`cdf_nearestBlcpDist_eq`, `cdf_nearestBlcpDist_of_neg`, Theorem 2), and counterexamples for Section III (`printedBandChordIntegral_ne_blcpBandChordIntegral`, `printedGeometricSum_two_lt_binomial`, `printedNonTaggedSum_three_lt_binomial`, `printedBlcpCdf_neg_example`).
