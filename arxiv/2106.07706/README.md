# Stochastic Elliptic Operators Defined by Non-Gaussian Random Fields with Uncertain Spectrum (`arXiv:2106.07706v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian Soize, *Stochastic elliptic operators defined by non-gaussian random fields with uncertain spectrum* (`arXiv:2106.07706v1`), authored strictly inside `namespace Papers.arxiv_2106_07706` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies found in `manuscriptArXiv.tex` (`arXiv:2106.07706v1`, Christian Soize, *Stochastic elliptic operators defined by non-gaussian random fields with uncertain spectrum*) during formalization in Lean 4. Each discrepancy is accompanied by a verified counterexample and the corresponding sharp or amended theorem proved inside `namespace Papers.arxiv_2106_07706` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Non-Gaussian moments of $h(\mathcal{G};\alpha)$ — Lemma 2(iii) (`manuscriptArXiv.tex:461`)

- **Compiled source statement** (`manuscriptArXiv.tex:461`, Section 2):
  > "If $\mathcal{G}$ is non-Gaussian with $E\{\mathcal{G}\} = 0$ and $E\{\mathcal{G}^2\} = 1$, we have $E\{h(\mathcal{G};\alpha)\} \not= \alpha$, but for $\alpha \to +\infty$, $E\{h(\mathcal{G};\alpha)\} \to \alpha$."
- **Observation**: Zero mean, unit variance, and non-Gaussianity do not preclude $E\{h(\mathcal{G};\alpha)\} = \alpha$ at a given $\alpha > 0$. Perturbing the standard normal density on $[-1, 1]$ by a polynomial on $[-1, 1]$ orthogonal to $(1, x, x^2, h(x; \alpha))$ yields a standardized non-Gaussian random variable satisfying $E\{h(\mathcal{G};\alpha)\} = \alpha$.
- **Sharp resolution & Lean witnesses** (`Papers/arxiv_2106_07706/GammaTransform.lean`):
  - Counterexample (`∀ α > 0`): `Papers.arxiv_2106_07706.exists_nonGaussian_normalized_integral_gammaTransform_eq` constructs a second-order non-Gaussian random variable on `(ℝ, volume.restrict (Icc 0 1))` with `E{G} = 0`, `E{G²} = 1`, and `E{h(G; α)} = α`.
  - Sharp existential form: `Papers.arxiv_2106_07706.exists_nonGaussian_normalized_integral_gammaTransform_ne` proves that for every `α > 0`, there exists a standardized non-Gaussian `G` with `E{h(G; α)} ≠ α`.
  - Universal asymptotic: `Papers.arxiv_2106_07706.tendsto_integral_gammaTransform_div_atTop` proves `E{h(G; α)} / α → 1` as `α → +∞` for every second-order random variable `G ∈ L²(P)`.
  - Remark 1 (`manuscriptArXiv.tex:504`): `integral_perturbedGramMatrix_diag` and `tendsto_integral_perturbedGramMatrix` verify `E{[C̃(x)]_{mn}} → [I₆]_{mn}` as `δ_c → 0⁺` without assuming strict inequality `E{h(G(x; S); α_m)} ≠ α_m`.

---

### 2. Positivity of coarse-grid discretized spectral mass — Lemma 3 (`manuscriptArXiv.tex:564–572`)

- **Compiled source statement** (`manuscriptArXiv.tex:571`, Section 3.2):
  > "...such that $m_G^\nu(\mathbb{R}^3) = \sum_{\boldsymbol{\beta}\in\mathcal{B}} s_{\boldsymbol{\beta}}^\Delta = \eta_\nu$ with $\eta_\nu > 0$. The sequence of measures $\{m_G^\nu(d\mathbf{k})\}_\nu$ converges narrowly towards the measure $m_G(d\mathbf{k})$ and the positive sequence $\{\eta_\nu\}_\nu$ converges towards $1$."
- **Observation**: Hypothesis 2 (`manuscriptArXiv.tex:531–547`) assumes continuity, quadrant symmetry, unit integral, and compact support $\overline{\mathbb{K}} = \operatorname{supp} s = \overline{\{s \neq 0\}}$, which permits $s$ to vanish along interior codimension-1 hyperplanes such as $k_j = \pm K_j / 2$. At a coarse even grid size ($\nu_s = 2$, $\widehat{\nu}_s = 1$), all midpoint sampling nodes lie at $\pm K_j / 2$, giving $\eta_\nu = 0$.
- **Sharp resolution & Lean witnesses** (`Papers/arxiv_2106_07706/SpectralMeasure.lean`):
  - Counterexample: `Papers.arxiv_2106_07706.isAdmissibleSpectralDensity_interiorZero` exhibits a $C^1$ piecewise polynomial, quadrant-symmetric, unit-mass spectral density with topological support $[-1, 1]^3$ satisfying every condition of Hypothesis 2, while `Papers.arxiv_2106_07706.spectralSampleMass_interiorZero_one_eq_zero` proves `spectralSampleMass (fun _ ↦ 1) interiorZeroSpectralDensity 1 = 0` at `ν_s = 2` (`ν̂_s = 1`).
  - Repaired convergence & positivity: `Papers.arxiv_2106_07706.tendsto_discretizedSpectralMeasure` and `Papers.arxiv_2106_07706.tendsto_spectralSampleMass` prove narrow convergence and `η_ν → 1` unconditionally as `ν̂_s → ∞` (whence `0 < η_ν` for sufficiently large grids, `exists_spectralSampleMass_approx_one`), and `Papers.arxiv_2106_07706.spectralSampleMass_pos_of_pos_on_openBox` proves `0 < η_ν` for all `ν̂_s ≥ 1` whenever `s > 0` on the open box `𝕂`.

---

### 3. Non-vanishing denominator condition for $\widetilde{\chi}_{\boldsymbol{\beta}}^\Delta([y])$ — Proposition 2 (`manuscriptArXiv.tex:659–674`) & Example 1(iv),(vi) (`manuscriptArXiv.tex:695–706`)

- **Compiled source statements** (`manuscriptArXiv.tex:640–669, 695–706`, Section 3.3):
  Definition 4 constructs $\widetilde{\chi}_{\boldsymbol{\beta}}^\Delta([y]) = a_{\boldsymbol{\beta}}([y])^2 (\sum_{\boldsymbol{\beta}'\in\mathcal{B}} a_{\boldsymbol{\beta}'}([y])^2)^{-1}$ from continuous functions $q_{\widehat{\boldsymbol{\beta}}}([y]; \delta_s)$ normalized only by $q_{\widehat{\boldsymbol{\beta}}}([\underline{y}]; \delta_s) = 1$. Proposition 2(i),(iii),(iv) asserts continuity on $\mathcal{C}_y = [0,1]^{3\times \widehat{\nu}_s}$ and $\sum_{\boldsymbol{\beta}\in\mathcal{B}} \widetilde{\chi}_{\boldsymbol{\beta}}^\Delta([y]) = 1$ for all $[y]\in\mathcal{C}_y$, while Example 1-(iv) only specifies $\delta_j > 0$.
- **Observation**: If $\sum_{\boldsymbol{\beta}'\in\mathcal{B}} a_{\boldsymbol{\beta}'}([y])^2$ vanishes at some $[y_0]\in\mathcal{C}_y$, the ratio is undefined (summing to $0 \neq 1$ under totalized division) and can exhibit different directional limits. In particular, using the separable linear modulation $q_{j,\widehat{\beta}_j}([y]; \delta_j) = 1 + \sqrt{12}\,\delta_j([y]_{j,\widehat{\beta}_j} - 1/2)$ of Example 1-(iv) with $\delta_j = 1$ and $\widehat{\nu}_s = 2$, all amplitudes vanish simultaneously at the interior matrix $[y_0]_{j,b} = 1/2 - 1/\sqrt{12} \in (0, 1)$, and approaching $[y_0]$ along two coordinate paths produces distinct limits $1/8$ and $0$.
- **Sharp resolution & Lean witnesses** (`Papers/arxiv_2106_07706/UncertainSpectralMeasure.lean` and `Papers/arxiv_2106_07706/SeparableSpectrumExample.lean`):
  - Counterexample (`ν̂_s = 2`, `δ_j = 1`): `Papers.arxiv_2106_07706.sum_fullAmplitude_sq_singularParamY`, `Papers.arxiv_2106_07706.not_exists_continuousOn_ratio_vanishingModFactor` (no continuous function on `paramSpaceY 2` satisfies the defining ratio relation off the zero locus), and `Papers.arxiv_2106_07706.not_continuousOn_perturbedSampleWeight_vanishingModFactor`.
  - Amended theorems: `Papers.arxiv_2106_07706.continuousOn_perturbedSampleWeight`, `Papers.arxiv_2106_07706.sum_perturbedSampleWeight_eq_one`, and `Papers.arxiv_2106_07706.perturbedSampleWeight_separable` add the non-vanishing denominator condition `0 < ∑ β', fullAmplitude χ q y β' ^ 2`; in Example 1, `Papers.arxiv_2106_07706.sum_fullAmplitude_separable_sq_pos` proves this denominator positivity holds uniformly on `𝒞_y` whenever `|δ_j| < 1 / √3` (covering Section 6's `δ_unc ∈ {0.2, 0.3, 0.4}`).

---

### 4. Physical-space weights in the pushforward spectral measure — Proposition 3 proof (`manuscriptArXiv.tex:771–773`)

- **Compiled source text** (`manuscriptArXiv.tex:771–773`, Section 3.4):
  After proving $E\{G^\nu(\mathbf{x};\mathcal{S})^2\} = 1$ using $\widetilde{\mu}_G^\nu(d\boldsymbol{\tau};[y]) = \sum_{\boldsymbol{\beta}\in\mathcal{B}} \widetilde{\chi}_{\boldsymbol{\beta}}^\Delta([y])\,\delta_{\boldsymbol{\tau}_{\boldsymbol{\beta}}}(\boldsymbol{\tau})$, the proof adds:
  > "Note that the spectral measure in $\mathbf{k}=(k_1,k_2,k_3)$ is such that $\widetilde{m}_G^\nu(d\mathbf{k};\mathcal{S}) = \widetilde{\mu}_G^\nu(d\boldsymbol{\tau};[y])$ with $\widetilde{m}_G^\nu(d\mathbf{k};\mathcal{S}) = \sum_{\boldsymbol{\beta}\in\mathcal{B}} \widetilde{s}_{\boldsymbol{\beta}}^\Delta(\mathbf{w},[y])\,\delta_{\mathbf{k}_{\boldsymbol{\beta}}}(\mathbf{k})$ in which $\widetilde{s}_{\boldsymbol{\beta}}^\Delta(\mathbf{w},[y]) = \widetilde{\chi}_{\boldsymbol{\beta}}^\Delta([y])\prod_{j=1}^3 (\pi/w_j)$ with $\mathcal{S} = \{\mathbf{w}, [y]\}$."
- **Observation**: Under the rescaling $\mathbf{k} = (\pi\tau_1/w_1, \pi\tau_2/w_2, \pi\tau_3/w_3)$, the pushforward of a discrete atomic probability measure preserves its Dirac masses unchanged: $\widetilde{m}_G^\nu(d\mathbf{k};\mathcal{S}) = \sum_{\boldsymbol{\beta}\in\mathcal{B}} \widetilde{\chi}_{\boldsymbol{\beta}}^\Delta([y])\,\delta_{\mathbf{k}_{\boldsymbol{\beta}}}(\mathbf{k})$ with total mass $1$. Multiplying the atomic weights by the continuous Lebesgue Jacobian factor $\prod_{j=1}^3 (\pi/w_j)$ changes the total mass to $\prod_{j=1}^3 (\pi/w_j)$ (for instance, $\pi^3 \neq 1$ when $\mathbf{w} = (1,1,1)$).
- **Sharp resolution & Lean witnesses** (`Papers/arxiv_2106_07706/GaussianField.lean`):
  - Correct pushforward identity: `Papers.arxiv_2106_07706.map_spectralRescaleMap_perturbedDimensionlessMeasure` and `Papers.arxiv_2106_07706.discretizedCorrelation_eq_integral_perturbedPhysicalSpectralMeasure`.
  - Witness showing mass discrepancy of the Jacobian-weighted atomic sum: `Papers.arxiv_2106_07706.jacobianWeightedSpectralMeasure_univ_eq_prod` and `Papers.arxiv_2106_07706.jacobianWeightedSpectralMeasure_univ_ne_one_unit`.

---

### 5. Exact vs. single-variable moment formula for $\Gamma_C^p$ — Proposition 4 proof (`manuscriptArXiv.tex:852`)

- **Compiled source text** (`manuscriptArXiv.tex:852`, Section 4):
  Defining $\Gamma_C = \sigma_c^2(4\sum_{m=1}^6 \alpha_m + 4\sum_{m=1}^6 \sum_{\boldsymbol{\beta}} (Z_{\boldsymbol{\beta}}^{mm})^2 + 2\sum_{m<n} \sum_{\boldsymbol{\beta}} (Z_{\boldsymbol{\beta}}^{mn})^2)$ from $21\nu$ i.i.d. Rayleigh random variables $Z_{\boldsymbol{\beta}}^{mn}$, the proof writes for $p \in \{2, 4\}$:
  > "$E\{\Gamma_C^p\} = 2 (2\sigma_c^2)^p \int_0^{+\infty} (2\sum_m \alpha_m + 27\nu z^2)^p\, z\,\exp(-z^2)\, dz = \underline{\gamma}_{p,C}^p < +\infty$."
- **Observation**: Because $\Gamma_C$ is an affine linear combination of $21\nu$ independent squared Rayleigh variables $(Z_{\boldsymbol{\beta}}^{mn})^2$ rather than $27\nu Z^2$ for a single Rayleigh variable $Z$, replacing the independent sum by a single-variable distribution preserves the mean ($p=1$) while strictly increasing moments of order $p \ge 2$ (strict Jensen gap). Specifically, for $p = 2$, $E\{\Gamma_C^2\} = (2\sigma_c^2)^2((2\sum_m \alpha_m + 27\nu)^2 + 39\nu)$, whereas $2(2\sigma_c^2)^2 \int_0^{+\infty} (2\sum_m\alpha_m + 27\nu z^2)^2 z \exp(-z^2)\, dz = (2\sigma_c^2)^2((2\sum_m\alpha_m + 27\nu)^2 + 729\nu^2)$, which is strictly larger whenever $\widehat{\nu}_s \ge 1$ and $\delta_c > 0$. Thus line 852 serves as a finite upper bound establishing $E\{\Gamma_C^2\}, E\{\Gamma_C^4\} < +\infty$ (Eq. (44)) rather than an equality.
- **Sharp resolution & Lean witnesses** (`Papers/arxiv_2106_07706/UncertainElasticityField.lean` and `Papers/arxiv_2106_07706/UncertainElasticityRegularity.lean`):
  - Exact second moment & strict inequality (`∀ ν̂_s ≥ 1, δ_c > 0`): `Papers.arxiv_2106_07706.integral_sq_gammaBoundCRV` and `Papers.arxiv_2106_07706.integral_sq_gammaBoundCRV_lt_rayleigh_integral`.
  - Concrete witness (`ν̂_s = 1`, `δ_c = 1/2`): `Papers.arxiv_2106_07706.exists_probSpace_gammaBoundCRV_sq_lt`.
  - Unchanged finiteness conclusions (`MemLp · 4`): `Papers.arxiv_2106_07706.memLp_gammaBoundCRV_four` and `Papers.arxiv_2106_07706.memLp_gammaBoundElasticityRV_four`.

## Source & Attribution

- **Title**: *Stochastic elliptic operators defined by non-gaussian random fields with uncertain spectrum*
- **Author(s)**: Christian Soize
- **Copyright**: Copyright © 2021 Christian Soize (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07706 (`arXiv:2106.07706`, formalized version `arXiv:2106.07706v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Axiom footprint**: Every theorem in `Papers.arxiv_2106_07706` compiles strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`.
- **Mathematical coverage**: Formalizes all mathematical definitions, assumptions, lemmas, propositions, corollaries, examples, remarks, and analytical boundary-value / homogenization results of Sections 2–6 (`manuscriptArXiv.tex`, `arXiv:2106.07706v1`): Definitions 1–8, Hypotheses 1–3, Lemmas 1–3, Propositions 1–5, Corollaries 1–2, Example 1(i)–(vi), Remarks 1–2, Section 5.6 Monte Carlo eigenvalue convergence (`Eq. (72)`), and Section 6 unit-cube orthotropic setup and RVE exceedance CDF difference formula (`Eq. (73)`), jointly inhabited in `Papers.arxiv_2106_07706.exists_section6_intended_domain_witness`.
- **Formalization notes & amended statements**: Five statement/proof discrepancies identified during formalization (Lemma 2(iii), Lemma 3, Proposition 2 / Example 1(iv),(vi), Proposition 3 proof note, and Proposition 4 moment formula) are paired with explicit counterexamples and exact amended statements under standard Lean axioms in `## Formalization Notes`.
- **Section 6 shear-modulus parameterization (`manuscriptArXiv.tex:1194`)**: Section 6(i) specifies the orthotropic Young moduli $(\underline{E}_1, \underline{E}_2, \underline{E}_3) = (10^{10}, 5 \times 10^9, 10^9)$ and Poisson coefficients $(\underline{\nu}_{23}, \underline{\nu}_{31}, \underline{\nu}_{12}) = (0.25, 0.15, 0.1)$ without printing numerical values for the three shear moduli $(G_{23}, G_{31}, G_{12})$. Accordingly, `section6ComplianceMatrix`, `section6ElasticityMatrix`, and `section6MeanMatrix` are formalized parametrically over all $G_{23}, G_{31}, G_{12} > 0$, proving positive definiteness (`posDef_section6ComplianceMatrix`) across the full positive octant, with $G_{23} = G_{31} = G_{12} = 10^9$ instantiated in `exists_section6_intended_domain_witness`.
- **Empirical numerical outputs (Section 6, Figures 1–3, Table 1)**: The finite-element mesh telemetry in Section 6(iv) and the simulated curves/extracted probabilities in Figures 1–3 (`figure1a.pdf`–`figure3c.pdf`) and Table 1 (`manuscriptArXiv.tex:1205–1291`) report empirical FEM/Monte Carlo simulation runs rather than deductive claims; the formalization covers all analytical definitions and probabilistic identities for Section 5.6 (`mcEigenvalueConvergence`, `integral_mcEigenvalueConvergence_sq_eq`, `ae_tendsto_mcEigenvalueConvergence`) and Section 6 (`section6Domain`, `wMinUniform`, `wMaxUniform`, `integral_id_uniformMeasure_section6`, `variance_id_uniformMeasure_section6`, `normalizedLargestEigenvalue`, `rveExceedanceProb_eq_cdf_sub`).
- **Indexing convention**: The paper labels matrix indices $1 \le m \le n \le 6$ and $1 \le j \le 3$; Lean uses zero-based `Fin 6` and `Fin 3`, so the source's diagonal offset $m - 1$ appears verbatim as `(m.1 : ℝ)`.

## Module Map

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Notations, §2 (`Def. 1`, `Eq. (1)–(11)`) | `Space3`, `VoigtVec`, `PosDefMatrix6`, `voigtEquiv`, `elasticityTensorOfMatrix`, `gammaTransform`, `upperFactorMatrix`, `gramMatrixField`, `maxEntMatrixMeasure` |
| `MatrixRandomField.lean` | §2 (`Def. 1`, `Lem. 1`, `Hyp. 1`, `Prop. 1`) | `isPosDefMatrixRandomField_elasticityFieldMatrix`, `isProbabilityMeasure_maxEntMatrixMeasure`, `maxEnt_gibbs_entropy_le`, `hasLaw_gramMatrixSym_maxEntMatrixMeasure`, `integrable_frobeniusNorm_inv_sq_gramMatrixField` |
| `GammaTransform.lean` | §2 (`Lem. 2`, `Rem. 1`) | `gammaTransform_le_two_mul_add_sq`, `integral_gammaTransform_of_isGaussian_normalized`, `exists_nonGaussian_normalized_integral_gammaTransform_eq`, `tendsto_integral_gammaTransform_div_atTop`, `tendsto_integral_perturbedGramMatrix` |
| `SpectralSampling.lean` | §3–§4 carriers (`Hyp. 2–3`, `Def. 2–7`) | `IsAdmissibleSpectralDensity`, `spectralGridPoint`, `discretizedSpectralMeasure`, `paramSpaceY`, `perturbedSampleWeight`, `paramSpaceS`, `rayleighAmplitude`, `detElasticityMatrix`, `coercivityConst` |
| `SpectralMeasure.lean` | §3.1–§3.3 (`Hyp. 2–3`, `Def. 2–3`, `Lem. 3`) | `tendsto_discretizedSpectralMeasure`, `tendsto_spectralSampleMass`, `isAdmissibleSpectralDensity_interiorZero`, `spectralSampleMass_interiorZero_one_eq_zero`, `map_dimensionlessDiscretizedMeasure` |
| `UncertainSpectralMeasure.lean` | §3.3 (`Def. 4`, `Prop. 2`) | `continuousOn_perturbedSampleWeight`, `sum_perturbedSampleWeight_eq_one`, `integral_paramY_eq_nominal`, `memLp_perturbedSampleWeight`, `not_exists_continuousOn_ratio_vanishingModFactor` |
| `SeparableSpectrumExample.lean` | §3.3 (`Ex. 1(i)–(vi)`) | `isAdmissibleSpectralDensity_separableTriangular`, `separableTriangularCorr1D_eq_sinc_sq`, `spatialCorrelationLength_separableTriangular`, `sum_fullAmplitude_separable_sq_pos`, `integral_sub_sqrt_halfAmplitude_separable_sq_div`, `perturbedSampleWeight_separable` |
| `GaussianField.lean` | §3.4 (`Def. 5–6`, `Prop. 3`) | `hasLaw_boxMuller_prod_gaussianReal`, `gaussianSpectralField`, `gaussianSpectralField_properties`, `map_spectralRescaleMap_perturbedDimensionlessMeasure`, `jacobianWeightedSpectralMeasure_univ_ne_one_unit` |
| `UncertainElasticityField.lean` | §4 & §5.4(i) (`Def. 7`, `Prop. 4`) | `xiGermFamily`, `xiRandomVec`, `unitMatrixFieldGivenS`, `elasticityFieldGivenS`, `gammaBoundCRV`, `memLp_gammaBoundCRV_four`, `integral_sq_gammaBoundCRV_lt_rayleigh_integral`, `exists_probSpace_gammaBoundCRV_sq_lt` |
| `UncertainElasticityRegularity.lean` | §4 (`Prop. 4`, `Cor. 1`, `Def. 8`, `Rem. 2`) | `isPosDefMatrixRandomField_elasticityFieldGivenS`, `corollary_elasticityFieldGivenS_bounds`, `uncertainElasticityField`, `uncertainElasticityField_bounds_and_regularity`, `tendsto_integral_uncertainElasticityField` |
| `EllipticBVP.lean` | §5.1, §5.3–§5.4 (`ℋ`, Voigt, `Eq. (50)–(62)`) | `strainInner`, `strainNorm`, `strainNorm_korn_poincare_coercive`, `voigt_tensor_contraction`, `affineBoundaryDisp`, `elasticBilinearFormOfField`, `elasticBilinearFormOfField_strain_coercive` |
| `EllipticHomogenization.lean` | §5.1, §5.3–§5.4 (`Prop. 5(i)–(ii)`) | `isWeakHomogElasticSolution_iff_isWeakNonhomogElasticSolution`, `detHomogSolution`, `detHomogSolution_existsUnique`, `detHomogSolution_strainNorm_le`, `detHomogSolution_continuousOn` |
| `EffectiveElasticity.lean` | §5.2, §5.4(ii), §5.5 (`Prop. 5(iii)`, `Eq. (52)`) | `detEffectiveTensor`, `detEffectiveMatrix_posDef`, `memLp_strainNorm_homogSolution_givenS`, `memLp_strainNorm_homogSolution_uncertain`, `detEffectiveEigenvalues`, `matrixOpNorm_uncertainEffectiveMatrix` |
| `EffectiveElasticityContinuity.lean` | §5.5 (`Prop. 5`, `Cor. 2` prep) | `continuousOn_detEffectiveMatrix`, `continuousOn_detEffectiveEigenvalues`, `aestronglyMeasurable_uncertainEffectiveMatrix`, `aestronglyMeasurable_uncertainEffectiveEigenvalues` |
| `HomogenizationApplication.lean` | §5.5 (`Cor. 2`), §5.6 (`Eq. (72)`), §6 (`Eq. (73)`) | `sum_detEffectiveEigenvalues_sq_le`, `corollary2_uncertainEffectiveEigenvalues`, `ae_tendsto_mcEigenvalueConvergence`, `section6Domain`, `posDef_section6ComplianceMatrix`, `rveExceedanceProb_eq_cdf_sub`, `exists_section6_intended_domain_witness` |

## Verification

All checks run cleanly under standard Lean axioms on the committed source tree:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2106_07706
lake exe axioms --module Papers.arxiv_2106_07706
```
