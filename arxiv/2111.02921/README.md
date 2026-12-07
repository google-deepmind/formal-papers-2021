# Formalization of `arXiv:2111.02921v5`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: Map-Assisted Constellation Design for mmWave WDM with OAM in Short-Range LOS Environment
- **Authors**: Yuan Wang, Chen Gong, Nuo Huang, Zhengyuan Xu
- **arXiv**: [arXiv:2111.02921v5](https://arxiv.org/abs/2111.02921) (`cs.IT`, `eess.SP`, `math.IT`; submitted `2021-11-04`, updated `2022-10-11`)
- **Namespace**: `Papers.arxiv_2111_02921`
- **Axioms**: Proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Scope

This formalization covers every analytical model, algebraic reformulation, link-gain ratio identity, monotonicity theorem, scaling-invariance theorem, and perturbation bound in the compiled paper (`Map_assisted_mmWave_WDM.tex`, Sections II, IV-A, IV-B, IV-C, and Appendices A–B), as well as compiling numerical counterexamples for four minor algebraic typos in the compiled TeX (documented in `## Formalization Notes`). Commented-out draft text in the source archive (`%`-commented sections and appendices excluded from the compiled PDF) is outside the scope of the paper.

## Module Structure

| File | Summary |
|:--- |:--- |
| [`Papers/arxiv_2111_02921.lean`](Papers/arxiv_2111_02921/) | Root export module re-exporting all formalization leaves |
| [`OamChannel.lean`](Papers/arxiv_2111_02921/OamChannel.lean) | Laguerre–Gaussian (LG) OAM beam geometry, complex channel response $h_i^l(r,\phi,z)$, azimuthal orthogonality, real link gain $g_i^l(r,z)$, and normalized radial formula |
| [`OamGainRatios.lean`](Papers/arxiv_2111_02921/OamGainRatios.lean) | Inter-wavelength and inter-mode link gain ratios ($a_{i,j}^l$, $a_i^{l_1,l_2}$), axial distance factor monotonicity and limit, radial unimodality around $\beta_{i,\max}^l$, and boundary asymmetry ratio $a_r(\Delta\beta)$ |
| [`ConstellationMed.lean`](Papers/arxiv_2111_02921/ConstellationMed.lean) | $M$-point complex constellations in $\mathbb{C}^U$, stacked real vector $\mathbf{x_p}$, block matrices $\mathbf{V}_D$ and $\mathbf{E}_{mn}$, quadratic distance identity, SCA minorizer soundness, MED $d_{\min}(\mathbf{H}, \mathcal{C})$, normalized MED difference $\Delta\bar{d}_{\min}$, and proportional Gram scaling invariance |
| [`PerturbationBounds.lean`](Papers/arxiv_2111_02921/PerturbationBounds.lean) | Frobenius matrix-vector submultiplicativity, **Theorem 1** (non-uniform link gain perturbation bound & $O(\|\Delta\mathbf{H}\|_F)$ corollary), **Theorem 2** (fixed-power allocation perturbation bound & $O(\|\mathbf{p}^{(o)} - \mathbf{p}^{(f)}\|_2)$ corollary), and joint intended-domain witness |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2111_02921/ErrataCounterexamples.lean) | Compiling counterexamples for the four compiled-source formula discrepancies listed in `## Formalization Notes` |

## Source-to-Lean Correspondence

| Compiled Source Reference | Lean Declaration(s) |
|:--- |:--- |
| `chapters/Sec2_SystemModel.tex`, `\eqref{equ.OAM_channel_response}` (lines 19–28) | `beamSpot`, `curvatureRadius`, `maxStrengthRadius`, `maxStrengthDist`, `oamChannelResponse`, `oamChannelResponse_azimuthal`, `oamAzimuthal_inner_integral` |
| `chapters/Sec2_SystemModel.tex`, `\eqref{equ.OAM_link_gain}` (line 29) | `oamLinkGain`, `normSq_oamChannelResponse`, `oamLinkGain_pos` |
| `chapters/Sec4_Constellation.tex`, `\eqref{equ.E_ij}`–`\eqref{equ.V_D}` (lines 16–26) | `Constellation`, `stackIndexEquiv`, `stackConstellation`, `realGramVD`, `blockE`, `quadForm_blockE_eq_normSq` |
| `chapters/Sec4_Constellation.tex`, `\eqref{equ.HighdimCons_original}`–`\eqref{equ.convexC}` (lines 47–60) | `avgConstellationPower`, `totalPowerBall`, `perChannelPowerSet`, `sca_linearization_sound`, `med`, `IsOptimalConstellation` |
| `chapters/Sec4_Constellation.tex`, `\eqref{equ.MED_distortion}` (lines 91–98) | `normMedDiff`, `normMedDiff_eq_one_sub_of_optimal` |
| `chapters/Sec4_Constellation.tex`, `\eqref{equ.gi_gj}` (lines 104–108) | `wavelengthGainRatio_eq`, `wavelengthGainRatio_zero_eq`, `wavelengthGainRatio_zFactor_strictMono`, `wavelengthGainRatio_zFactor_tendsto`, `wavelengthGainRatio_zFactor_limit_lt_one` |
| `chapters/Sec4_Constellation.tex`, `\eqref{equ.gl1_gl2}` (lines 109–111) | `modeGainRatio_eq`, `modeGainRatio_zero_eq`, `modeGainRatio_one_zero_at_betaMax` |
| `chapters/Sec4_Constellation.tex`, `\eqref{equ.aij1_aij2}` (lines 114–126) | `wavelengthGainRatio_posRatio_eq`, `modeGainRatio_posRatio_eq`, `oamChannelMatrix`, `linkGainMatrix`, `linkGainMatrix_proportional_of_uniform_ratios`, `linkGainMatrix_proportional_zeroMode_of_same_beta`, `isOptimalConstellation_of_gram_proportional` |
| `chapters/Sec4_Constellation.tex`, Theorem 1 (`theorem.dmin_diff_nonuniform_linkgain`, lines 129–140) & `chapters/Appendices.tex`, Appendix A (lines 142–159) | `norm_mulVec_le_frobenius_mul`, `medDiff_nonuniform_linkgain_bound`, `medDiff_nonuniform_linkgain_isBigO` |
| `chapters/Sec4_Constellation.tex`, `\eqref{equ.OAM_link_gain_new}` & radial unimodality (lines 143–148) | `oamLinkGain_radial`, `oamLinkGain_radial_zero`, `betaMax`, `oamLinkGain_strictMonoOn_left`, `oamLinkGain_strictAntiOn_right`, `oamLinkGain_zero_strictAntiOn`, `modeGainRatio_strictMonoOn` |
| `chapters/Sec4_Constellation.tex`, `\eqref{equ.OAM_link_gain_deltabeta}` & monotonicity (lines 150–155) | `boundaryGainRatio_eq`, `hasDerivAt_boundaryGainRatio`, `boundaryGainRatio_strictMonoOn`, `one_lt_boundaryGainRatio` |
| `chapters/Sec4_Constellation.tex`, Theorem 2 (`theorem.dmin_diff_power_allocation`, lines 168–179) & `chapters/Appendices.tex`, Appendix B (lines 161–200) | `powerAmpMatrix`, `medPower`, `normMedDiffPower`, `medDiff_power_allocation_bound`, `medDiff_power_allocation_isBigO`, `intendedDomain_joint_witness` |

## Formalization Notes

The following discrepancies appear in the compiled TeX of Yuan Wang, Chen Gong, Nuo Huang, and Zhengyuan Xu, *"Map-Assisted Constellation Design for mmWave WDM with OAM in Short-Range LOS Environment"* (`arXiv:2111.02921v5`). None of these discrepancies affect the main perturbation bounds (Theorems 1 and 2) or the scaling-invariance results.

### 1. Missing $\lambda_a / \lambda_i$ Factor in `\eqref{equ.gi_gj}` and `\eqref{equ.aij1_aij2}`

- **Source location**: `chapters/Sec4_Constellation.tex`, Equation `\eqref{equ.gi_gj}` (line 106), line 108, and Equation `\eqref{equ.aij1_aij2}` (line 115).
- **Description**: Substituting $r = \beta r_{a,\max}^{l_m}(z)$ with $(r_{a,\max}^{l_m}(z))^2 = \frac{1}{2}|l_m| \omega_a^2 (1 + z^2/z_R^2)$ and $\omega_u^2 / \omega_i^2 = \lambda_u / \lambda_i$ (from common Rayleigh distance $z_R = \pi \omega_u^2 / \lambda_u$) into `\eqref{equ.OAM_link_gain}` yields
  $$
  g_i^l(\beta r_{a,\max}^{l_m}(z), z) \propto \exp\!\left(-\frac{\lambda_a |l_m|}{\lambda_i} \beta^2\right),
  $$
  as correctly written in `\eqref{equ.OAM_link_gain_new}` (line 146). Taking the ratio $g_i^l / g_j^l$ therefore produces the exponential
  $$
  \exp\!\left(\beta^2 |l_m| \frac{\lambda_a}{\lambda_i}\left(\frac{\lambda_i}{\lambda_j} - 1\right)\right),
  $$
  whereas `\eqref{equ.gi_gj}` and `\eqref{equ.aij1_aij2}` omit the factor $\lambda_a / \lambda_i$ (which equals $1$ only when $\lambda_a = \lambda_i$).
- **Formalization**: Amended in `wavelengthGainRatio_eq` and `wavelengthGainRatio_posRatio_eq` ([`OamGainRatios.lean`](Papers/arxiv_2111_02921/OamGainRatios.lean)), with a concrete disproof of the unscaled exponent in `erratum_gi_gj_missing_factor_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2111_02921/ErrataCounterexamples.lean)).

### 2. Omitted $z$-Distance Ratio in `\eqref{equ.aij1_aij2}` for $l \neq 0$ and $z_1 \neq z_2$

- **Source location**: `chapters/Sec4_Constellation.tex`, Equation `\eqref{equ.aij1_aij2}` (lines 115–116).
- **Description**: In `\eqref{equ.gi_gj}`, the axial distance factor
  $$
  F_z(z) = \frac{\omega_j^2 \frac{|l|}{2}\left(1 + \frac{z^2}{z_R^2}\right) + z^2}{\omega_i^2 \frac{|l|}{2}\left(1 + \frac{z^2}{z_R^2}\right) + z^2}
  $$
  is strictly increasing in $|z|$ whenever $\lambda_i > \lambda_j$ and $l \neq 0$. Consequently, at two distinct axial distances $z_1 \neq z_2$ with the same normalized radius $\beta_1 = \beta_2$, the ratio $a_{i,j}^l(\beta_1, z_1) / a_{i,j}^l(\beta_2, z_2)$ contains the factor $F_z(z_1) / F_z(z_2) \neq 1$ (and similarly $a_i^{l_1,l_2}(\beta_1, z_1) / a_i^{l_1,l_2}(\beta_2, z_2)$ contains $(d_{i,m}^{l_2}(z_1)/d_{i,m}^{l_1}(z_1))^2 / (d_{i,m}^{l_2}(z_2)/d_{i,m}^{l_1}(z_2))^2$ when $|l_1| \neq |l_2|$). Both ratios equal $1$ identically when $\beta_1 = \beta_2$ and $z_1 = z_2$ (or when $l = 0$).
- **Formalization**: Exact two-position identities are proved in `wavelengthGainRatio_posRatio_eq` and `modeGainRatio_posRatio_eq` ([`OamGainRatios.lean`](Papers/arxiv_2111_02921/OamGainRatios.lean)), and a concrete counterexample for $z_1 \neq z_2$ is proved in `erratum_aij1_aij2_z_dependence_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2111_02921/ErrataCounterexamples.lean)).

### 3. Asymptotic Limit of the Axial Distance Factor in `\eqref{equ.gi_gj}`

- **Source location**: `chapters/Sec4_Constellation.tex`, line 108.
- **Description**: For $\lambda_i > \lambda_j$ (so $\omega_i > \omega_j$) and $l \neq 0$, dividing numerator and denominator of $F_z(z)$ by $z^2$ shows that as $z \to \infty$, $F_z(z)$ increases monotonically toward
  $$
  \lim_{z \to \infty} F_z(z) = \frac{1 + \frac{\omega_j^2 |l|}{2 z_R^2}}{1 + \frac{\omega_i^2 |l|}{2 z_R^2}} < 1,
  $$
  rather than $1$ (in the mmWave regime $\omega_i^2 |l| / (2 z_R^2) \ll 1$, this limit is numerically close to $1$, e.g., $\approx 0.99998$ for $f_i = 60\text{ GHz}, f_j = 65\text{ GHz}, z_R = 4\text{ m}, l = 2$).
- **Formalization**: Exact monotonicity and limit are proved in `wavelengthGainRatio_zFactor_strictMono`, `wavelengthGainRatio_zFactor_tendsto`, and `wavelengthGainRatio_zFactor_limit_lt_one` ([`OamGainRatios.lean`](Papers/arxiv_2111_02921/OamGainRatios.lean)), with a counterexample in `erratum_zFactor_limit_ne_one_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2111_02921/ErrataCounterexamples.lean)).

### 4. Sign of the Exponent in `\eqref{equ.OAM_link_gain_deltabeta}`

- **Source location**: `chapters/Sec4_Constellation.tex`, Equation `\eqref{equ.OAM_link_gain_deltabeta}` (line 153).
- **Description**: Evaluating $g_i^l(\beta_{i,\max}^l + \Delta\beta, z) / g_i^l(\beta_{i,\max}^l - \Delta\beta, z)$ from `\eqref{equ.OAM_link_gain_new}` gives
  $$
  \exp\!\left(-\frac{\lambda_a |l_m|}{\lambda_i}\left((\beta_{i,\max}^l + \Delta\beta)^2 - (\beta_{i,\max}^l - \Delta\beta)^2\right)\right) = \exp\!\left(-\frac{|l_m| \lambda_a}{\lambda_i} 4 \Delta\beta \beta_{i,\max}^l\right),
  $$
  with a minus sign in the exponent. With this negative exponent, the logarithmic derivative simplifies to $\frac{\partial \ln a_r}{\partial \Delta\beta} = \frac{4 |l| (\Delta\beta)^2}{\beta_{i,\max}^l (\beta_{i,\max}^l + \Delta\beta)(\beta_{i,\max}^l - \Delta\beta)} > 0$ on $(0, \beta_{i,\max}^l)$, so both $a_r > 1$ and $\partial a_r / \partial \Delta\beta > 0$ hold as stated on line 155.
- **Formalization**: Proved in `boundaryGainRatio_eq`, `hasDerivAt_boundaryGainRatio`, `boundaryGainRatio_strictMonoOn`, and `one_lt_boundaryGainRatio` ([`OamGainRatios.lean`](Papers/arxiv_2111_02921/OamGainRatios.lean)), with a counterexample to the positive exponent in `erratum_boundaryGainRatio_sign_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2111_02921/ErrataCounterexamples.lean)).

### 5. Noise-Power Notation $N_i$ in Appendix B

- **Source location**: `chapters/Appendices.tex`, lines 172–176.
- **Description**: In the proof of Theorem 2 (`theorem.dmin_diff_power_allocation`), lines 172–176 write $\sum_{i=1}^N \frac{|h_i|^2}{N_i} \cdots$ whereas the theorem statement (`\eqref{theorem.dmin_diff_power_allocation}`, line 172) and line 176 use $\|\mathbf{H}\mathbf{s}_d\|_2^2 = \sum_{i=1}^N |h_i|^2 |s_d(i)|^2$ without $1/N_i$ (an artifact of an earlier noise-normalized SNR notation). Under uniform AWGN variance $N_i = N_0$, the factor $1/N_0$ cancels identically between numerator and denominator.
- **Formalization**: Proved directly on $\|\mathbf{H}\mathbf{s}_d\|_2^2$ and $\|\mathbf{H}\mathbf{A}^{(o)}\mathbf{s}_d\|_2^2$ in `medDiff_power_allocation_bound` ([`PerturbationBounds.lean`](Papers/arxiv_2111_02921/PerturbationBounds.lean)).

## Source & Attribution

- **Original Work**: Yuan Wang, Chen Gong, Nuo Huang, and Zhengyuan Xu, *"Map-Assisted Constellation Design for mmWave WDM with OAM in Short-Range LOS Environment"*, `arXiv:2111.02921` (`v1`), available at <https://arxiv.org/abs/2111.02921>.
- **Copyright Notice**: Copyright © 2021 the author(s).
- **License**: Licensed under the Creative Commons Attribution 4.0 International License (**CC BY 4.0**), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: Provided without warranties of any kind (see Section 5 of the CC BY 4.0 legal code).
- **Modifications**: Mathematical definitions, statements, and proofs have been translated and formalized in Lean 4; minor algebraic typos in intermediate expressions are documented in `## Formalization Notes`. No endorsement of this adaptation by the original authors is implied.
