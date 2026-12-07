# Formalization of `arXiv:2109.04296v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marcos Caso-Huerta, Antonio Degasperis, Sara Lombardo, and Matteo
Sommacal, *A new integrable model of long wave-short wave interaction and linear stability
spectra* (`arXiv:2109.04296v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *A new integrable model of long wave-short wave interaction and linear stability spectra*
- **Author(s)**: Marcos Caso-Huerta, Antonio Degasperis, Sara Lombardo, Matteo Sommacal
- **Copyright**: Copyright © 2021 Marcos Caso-Huerta, Antonio Degasperis, Sara Lombardo, Matteo Sommacal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.04296 (`arXiv:2109.04296v1`); DOI: https://doi.org/10.1098/rspa.2021.0408; Proc. R. Soc. A. 477, 20210408 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Coverage

The formalization covers all definitions, algebraic and differential identities, theorems, and
propositions of `main.tex` (`arXiv:2109.04296v1`), proved under
standard Lean axioms:

- **Section 1 & Section 4 (Equations, Reductions, Gauge Transformations, Conservation Laws)**:
  The unified YON system (`IsYONSolutionAt`), its reductions to the Yajima-Oikawa
  (`isYOSolutionAt_iff_yon`) and Newell (`isNewellSolutionAt_iff_yon`) systems, the gauge
  equivalences (`isYONSolutionAt_gauge_iff`, `isLS2SolutionAt_gauge_iff`), and the first two
  conservation laws (`IsYONSolutionAt.conservation_law_one`,
  `IsYONSolutionAt.conservation_law_two`).
- **Section 2 (3×3 Lax Pair & Theorem 2.1)**:
  Polynomial 3×3 Lax pair (`laxX`, `laxT`, `laxB`, `laxC`), compatibility equivalences
  (`isLaxCompatibleAt_iff_evolution`, `isLaxCompatibleAt_iff_offDiag_evolution`), linearized
  operator `linearizedOp`, Theorem 2.1 (`theorem_one_F_solves_linearized`), and the adjugate /
  cross-product eigenmode representation (`adjugate_apply_eq_crossProduct`,
  `mul_basisMat_adjugate_eq`, `eigenmodeF_basisMat_eq`).
- **Section 3.1 (YON Lax Pair & Linearized System)**:
  Matrix realization `yonQ`, `yonA`, `yonB`, `yonC`, equivalence between the YON PDE and Lax
  compatibility (`isYONSolutionAt_iff_laxCompatible`), and equivalence between the linearized YON
  system and `linearizedOp` (`isLinearizedYONAt_iff_linearizedOp`).
- **Section 3.2 (Continuous-Wave Solution & Exponential Instability)**:
  The CW solution `(cwS, cwL)` (`cw_isYONSolution`), fundamental matrix `\hat{Ψ}` (`cwPsiHat`)
  with unit determinant (`det_cwPsiHat`) solving the Lax pair ODEs (`cwPsiHat_solves_laxPair`),
  eigenvector mode formula (`cwEigenmodeF_eq`), and the full algebraic-analytic instability bridge
  (`cw_instability_exponential_growth`) showing exponential time growth of a linearized mode for
  every parameter choice with `r ≠ 0`.
- **Section 3.3 (Cubic Stability Spectra & Propositions 3.1–3.3)**:
  Spectra `stabilitySpectrum` (`S`) and `stabilitySpectrumLambda` (`S^Λ`), scaling symmetry
  (`scale_mem_stabilitySpectrumLambda`), real-axis discriminant criterion (Proposition 3.1:
  `mem_stabilitySpectrumLambda_real_iff`), real-axis gap classification (Proposition 3.2:
  `hasNonDegenerateRealSpectralGap_iff'`, sharpened criterion `hasRealSpectralGap_iff`, and threshold
  counterexample `prop2_threshold_counterexample`), auxiliary polynomial `polyPcal`, and conjugation
  symmetry (Proposition 3.3: `star_mem_stabilitySpectrumLambda_iff`, `star_mem_stabilitySpectrum_iff`).
- **Section 3.4 (Spectral Classification, Dispersion Relation, & Proposition 3.4)**:
  `Λ`-discriminant factorization `Q = 4 Q₁² Q₂` (`polyQ_eq_four_mul_sq_mul`), `Δ_ζ Q₂`
  (`polyQ₂_discr`), complete regime classification including `q = 0` and thresholds, dispersion
  relation `dispersionH` (`dispersionH_kDiff_omegaDiff_eq_zero`), frequency/gain formulas
  (`re_omegaDiff_of_im_kDiff_eq_zero`, `gainMode_of_im_kDiff_eq_zero`), `ζ = 0` endpoint remark
  (`q0_endpoint_gain_zero_counterexample`), and Proposition 3.4 (`spectrum_classification`,
  `spectrum_trichotomy`, `isCWLinearlyStable_iff`, `r_eq_zero_frequencies`, `baseband_vs_passband`).

As noted in `main.tex:215-216`, global completeness of the Fourier-like integral representation
(Eq. (24)) for arbitrary localized perturbations is deferred by the paper itself to
spectral-analytic methods; Figures 1–2 illustrate numerical spectra and gain curves. Minor boundary
refinements (Proposition 3.2 at `r = (8/27) q^3` and the `ζ = 0` endpoint gain) are documented in
[Formalization Notes](#formalization-notes).

## Module Map

- [LaxLinearization.lean](Papers/arxiv_2109_04296/LaxLinearization.lean) — Section 2: 3×3 Lax pair, compatibility, Theorem
  2.1, and cross-product eigenmodes.
- [YONModel.lean](Papers/arxiv_2109_04296/YONModel.lean) — Sections 1, 3.1, 4: YON equations, reductions, gauge
  transformations, conservation laws, YON Lax pair, and linearized YON equivalence.
- [CubicSpectrum.lean](Papers/arxiv_2109_04296/CubicSpectrum.lean) — Section 3.3: real-cubic trichotomy, spectra `S`/`S^Λ`,
  and Propositions 3.1–3.3.
- [SpectralClassification.lean](Papers/arxiv_2109_04296/SpectralClassification.lean) — Section 3.4: `Q = 4 Q₁² Q₂`, `Q₂`
  classification, dispersion `H(k, ω)`, frequencies/gain, and Proposition 3.4.
- [ContinuousWave.lean](Papers/arxiv_2109_04296/ContinuousWave.lean) — Section 3.2: CW solution, `\hat{Ψ}`, `cwEigenmodeF_eq`,
  and exponential instability for `r ≠ 0`.
- [Formalization Notes](#formalization-notes) — Statement discrepancies, counterexamples, and sharp repairs.

## Formalization Notes

The items below record minor boundary discrepancies encountered when formalizing Marcos Caso-Huerta,
Antonio Degasperis, Sara Lombardo, and Matteo Sommacal, *A new integrable model of long wave-short
wave interaction and linear stability spectra* (`arXiv:2109.04296v1`, `main.tex`).
Both discrepancies are local boundary refinements and do not affect the downstream spectral
classification or continuous-wave stability results.

### 1. Real-axis spectral gap threshold at `27 r = 8 q^3` (Proposition 3.2, `main.tex:483-491`, `main.tex:643-644`)

- **Source text**: Proposition 3.2 (`main.tex:483-491`) states that the reduced
  stability spectrum $\mathbb{S}^{\Lambda}$ has a finite gap on the real axis if and only if
  $\Delta_{\Lambda}\Delta_w P(w, \Lambda) = 16r(8q^3 - 27r)^3 > 0$, i.e., iff $r(8q^3 - 27r) > 0$,
  and later (`main.tex:643-644`) describes the threshold $27r - 8q^3 = 0$ as a case *"where
  however the gap is reduced to just one point"*.
- **Counterexample (`Papers.arxiv_2109_04296.prop2_threshold_counterexample`)**:
  At $(q, r) = (1, 8/27)$, we have $\Delta_{\Lambda}\Delta_w P(w, \Lambda) = 0$ and
  $\neg\bigl(0 < \frac{8}{27}(8\cdot 1^3 - 27\cdot\frac{8}{27})\bigr)$, yet
  $$\mathbb{S}^{\Lambda} \cap \mathbb{R} = \left\{-\tfrac{1}{3}\right\} \cup \left[\tfrac{8}{3}, \infty\right),$$
  so the open interval $(-1/3, 8/3)$ of positive width $3$ is disjoint from
  $\mathbb{S}^{\Lambda}$ and bounded on both sides by real points in $\mathbb{S}^{\Lambda}$.
  More generally, for any $q \neq 0$ and $27r = 8q^3$ (`real_spectrum_threshold_eight_twenty_sevenths`),
  $\mathbb{S}^{\Lambda} \cap \mathbb{R} = \{-\frac{1}{3}q^2\} \cup [\frac{8}{3}q^2, \infty)$, so it
  is the *left bounded real band* $[-\frac{1}{3}q^2, -\frac{1}{3}q^2]$ that degenerates to a single
  isolated point, while the gap $(-\frac{1}{3}q^2, \frac{8}{3}q^2)$ retains width $3q^2 > 0$.
- **Sharp formalization (`Papers/arxiv_2109_04296/CubicSpectrum.lean`)**:
  - `hasRealSpectralGap_iff` proves that a real-axis finite spectral gap `(a, b)` bounded by real
    points `a, b ∈ S^Λ` exists iff `0 < q * r ∧ q * r ≤ (8 / 27) * q ^ 4`.
  - `hasNonDegenerateRealSpectralGap_iff` and `hasNonDegenerateRealSpectralGap_iff'` prove that a
    *non-degenerate* real spectral structure `[Λ₀, Λ_-] ∪ [Λ_+, ∞)` with `Λ₀ < Λ_- < Λ_+` holds
    iff `0 < 16 * r * (8 * q ^ 3 - 27 * r) ^ 3`, equivalently `0 < r * (8 * q ^ 3 - 27 * r)`.

### 2. Vanishing of the gain at `\zeta = 0` branch endpoints (`main.tex:697-702`)

- **Source text**: After deriving $\Gamma_3(\lambda) = |\mathrm{Im}(\omega_3)| = \frac{2}{3}|k_3 \mathrm{Im}(k_1)|$
  (Eq. (67), `main.tex:698-701`), the text (`main.tex:702`) states *"which is non-vanishing
  as far as $\Lambda$ remains on the non-real component of the spectrum."*
- **Boundary counterexample (`Papers.arxiv_2109_04296.q0_endpoint_gain_zero_counterexample`)**:
  At $(q, r) = (0, 1)$ and $\Lambda = (27/4)^{1/3} e^{2\pi i / 3}$ (corresponding to the $\zeta = 0$
  endpoint of the B-type complex branch, where $\mathcal{P}(0, \Lambda) = 0$, consistent with
  Figure 1(b)), we have $\mathrm{Im}(\Lambda) \neq 0$ and $\Lambda \in \mathbb{S}^{\Lambda}$, yet two
  roots of $P(w, \Lambda)$ coalesce. In the paper's 1-based indexing ($k_3, \omega_3, \Gamma_3$) —
  corresponding to Lean's 0-based `Fin 3` index `2` (`kDiff w 2`, `omegaDiff w 2`, `gainMode w 2`) —
  this gives `kDiff w 2 = 0`, `omegaDiff w 2 = 0`, and zero gain `gainMode w 2 = 0` (i.e.
  $k_3 = 0$, $\omega_3 = 0$, $\Gamma_3(\lambda) = 0$).
- **Sharp formalization (`Papers/arxiv_2109_04296/SpectralClassification.lean`, `ContinuousWave.lean`)**:
  - `q0_endpoint_gain_zero_counterexample` exhibits the exact $\zeta = 0$ endpoint vanishing.
  - `isCWLinearlyStable_iff`, `baseband_vs_passband`, and `cw_instability_exponential_growth`
    confirm that whenever $r \neq 0$, selecting an interior parameter $\zeta > 0$ in
    `complexSliceSet q r` produces $\Lambda \in \mathbb{S}^{\Lambda} \setminus \mathbb{R}$ with
    $k_n \neq 0$, strictly positive gain $\Gamma_n > 0$, and exponential time growth of a
    linearized continuous-wave mode.
