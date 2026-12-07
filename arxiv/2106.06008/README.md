# Formalization of *On the Bound of Energy Consumption in Cellular IoT Networks*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bassel Al Homssi, Akram Al-Hourani, Sathyanarayanan Chandrasekharan, Karina Mabell Gomez, and Sithamparanathan Kandeepan, *On the Bound of Energy Consumption in Cellular IoT Networks* (`arXiv:2106.06008v1`, DOI `10.1109/TGCN.2019.2960061`), derived from `Energy_Bounds.tex`.

## Source & Attribution

- **Title**: *On the Bound of Energy Consumption in Cellular IoT Networks*
- **Author(s)**: Bassel Al Homssi, Akram Al-Hourani, Sathyanarayanan Chandrasekharan, Karina Mabell Gomez, Sithamparanathan Kandeepan
- **Copyright**: Copyright © 2021 Bassel Al Homssi, Akram Al-Hourani, Sathyanarayanan Chandrasekharan, Karina Mabell Gomez, Sithamparanathan Kandeepan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.06008 (`arXiv:2106.06008v1`); DOI: https://doi.org/10.1109/TGCN.2019.2960061; arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2106_06008` and are proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Real.lambertW`, `TauCeti.Probability.IsPoissonRandomMeasure`, `MeasureTheory.Measure.sphericalContact`, `Metric.voronoiCell`, `EuclideanSpace ℝ (Fin 2)`, `polarCoord`, `Real.Gamma`, `ordinaryHypergeometric`, `ProbabilityTheory.IndepFun`, `ProbabilityTheory.expMeasure`, `ProbabilityTheory.gammaMeasure`, and layercake integration).

- **Analytical coverage**: Formalizes all mathematical models, identities, inequalities, stochastic geometry derivations, and comparisons in Sections 3–5 (`Eqs. (1)–(25)` and `` = Eq. (26) for regular hexagonal Voronoi cells), together with concrete joint non-vacuity witnesses using Table 1 hardware/channel parameters.
- **Discrepancies & disproofs**: Four statement discrepancies in the preprint (non-concavity of link energy, Eq. (23) MHC finite-cutoff hazard integral, Eq. (24) integer-$\alpha$ poles, and infinite $\mathbb{E}[1/h]$ under $h \sim \mathrm{Exp}(1)$ Rayleigh fading) are formally disproved and repaired or paired with constructive alternatives (`Gamma(2, 2)` fading); see [Formalization Notes](#formalization-notes).
- **Empirical / experimental sections**: Section 6 (empirical Australian Telstra/Optus/Vodafone ACMA base-station deployment plots and Monte Carlo comparisons) and the Appendix (LoRaWAN mDot oscilloscope and RF power measurements motivating Eq. (4)) are empirical/simulation validations rather than mathematical theorems; their underlying analytical equations (`Eqn_lambda` and `Eqn_Eta`) are formalized.

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [`Papers/arxiv_2106_06008.lean`](Papers/arxiv_2106_06008/) | Root export module importing all seven paper submodules |
| [`EnergyModel.lean`](Papers/arxiv_2106_06008/EnergyModel.lean) | Section 3–4 (`Eqn_Shannon`, `Eqn_SINR_Basic`, `Eqn_PathLoss`, `Eqn_Eta`, `eq_energy_main`, `Eq_6`, `Eqn_Optimal_SNR_para`, `Eqn_Optimal_Pt`, `Eqn_Optimal_SNR`, `Eq_Estart`, `Eq_restrictedQoS`, `Table_Notations`): Lambert $W$ global minimization, stationarity, monotonicity, restricted-QoS bound, non-concavity disproofs |
| [`ContactDistancePPP_MHC.lean`](Papers/arxiv_2106_06008/ContactDistancePPP_MHC.lean) | Section 5.1.1–5.1.2 (`Eqn_CDFContact`, `Eqn_PPP_CDF`, `Eqn_PPP_PDF`, `Eqn_Expect_CDP`, `intensity`, `Eqn_MHC_CDF_2`, `Eqn_MHC_CDF_3`, `Eqn_Expect_CDM`): PPP `sphericalContact` and Gamma moments, MHC asymptotic intensity limit, lens area bounds, CDF/PDF normalization, scaling, strict moment anti-monotonicity, and Eq. (23) disproof |
| [`TriangularLatticeVoronoi.lean`](Papers/arxiv_2106_06008/TriangularLatticeVoronoi.lean) | Section 5.1.3 & Section 6 (`Eqn_lambda`): planar triangular lattice `triLatticeSet`, regular hexagon Voronoi cell identification (`Metric.voronoiCell`), polar-coordinate area reduction, and Voronoi inverse-area identity `1 / lam` |
| [`TriangularLatticeGeometry.lean`](Papers/arxiv_2106_06008/TriangularLatticeGeometry.lean) | Section 5.1.3 (`Eqn_TRI_CDF`, `Eqn_TRI_PDF`): closed-form triangular-lattice CDF and PDF, shifted-lattice `sphericalContact` evaluation, global continuity, fundamental-theorem derivative, monotonicity, and unit integral |
| [`TriangularLatticeMoments.lean`](Papers/arxiv_2106_06008/TriangularLatticeMoments.lean) | Section 5.1.3 (`Eqn_Expect_CDT`): cosine-integral and unconditional `${}_2F_1(1/2, (\alpha+3)/2; 3/2; 1/4)` moment formulas, Eq. (24) derivation for non-integer `α`, integer-pole disproof at `α = 1`, `TRI ≤ MHC ≤ PPP` stochastic dominance and moment ordering, and `TRI` intensity monotonicity |
| [`CellularEnergy.lean`](Papers/arxiv_2106_06008/CellularEnergy.lean) | Section 5.2–5.3 (`Eq_ExpUnrest`, `Eqn_Expect_Energy_QoS`): unrestricted expected energy product and iterated-density formulas, restricted-QoS factorization under `IndepFun` / `iIndepFun`, Rayleigh `h ~ Exp(1)` non-integrability disproofs, and constructive `Gamma(2, 2)` product law witness |
| [`RegularityComparison.lean`](Papers/arxiv_2106_06008/RegularityComparison.lean) | Section 5.3 (`Eqn_Expect_Energy_QoS`, regularity and intensity comparisons): MHC/TRI contact measures, restricted-QoS specializations, layercake regularity ordering `TRI ≤ MHC ≤ PPP` and intensity anti-monotonicity for both unrestricted and restricted QoS |

## Formalization Notes

All counterexamples, disproof theorems, and repaired formulas below are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) against the compiled source `Energy_Bounds.tex` (`arXiv:2106.06008v1`).

### 1. Link-Level Energy Function Is Non-Concave (`Energy_Bounds.tex:178`)

- **Source statement**: Section 4.1 (`Energy_Bounds.tex:178`) writes that Eq. (5) (``) is "concave in nature" before differentiating and setting the derivative to zero to find the optimal RF transmit power $P_t^*$.
- **Discrepancy**: For every choice of positive hardware and channel parameters ($N_m, B, L, P_I + P_N, \eta, P_o > 0$), the link-level energy function attains a strict global minimum at $\gamma^*$ (``, equivalently $P_t^*$), is strictly decreasing on $(0, \gamma^*]$ (`Papers.arxiv_2106_06008.strictAntiOn_energyConsumption_Ioc`), strictly increasing on $[\gamma^*, \infty)$ (`Papers.arxiv_2106_06008.strictMonoOn_energyConsumption_Ici`), and fails concavity on $(0, \infty)$.
- **Formalization & disproof**: Disproved unconditionally for all positive parameters in both SINR and transmit-power coordinates by `Papers.arxiv_2106_06008.not_concaveOn_energyConsumption` and `Papers.arxiv_2106_06008.not_concaveOn_energyOfPower`, while the global optimality and uniqueness theorems (`Papers.arxiv_2106_06008.minEnergy_le_energyConsumption`, `Papers.arxiv_2106_06008.energyConsumption_eq_minEnergy_iff`, `Papers.arxiv_2106_06008.minEnergy_le_energyOfPower`, `Papers.arxiv_2106_06008.energyOfPower_eq_minEnergy_iff`) hold intact. (Additionally, `Energy_Bounds.tex:215` invokes $\gamma_o \ge \gamma^*$ for Eq. (11), whereas `Papers.arxiv_2106_06008.minEnergy_le_restrictedEnergy` holds for all $\gamma_o > 0$ satisfying Eq. (12).)

### 2. MHC Hazard Upper Limit in `f_{MHC}` and Eq. (23) (`Energy_Bounds.tex:261,317`)

- **Source statement**: Section 5.1.2 (`Energy_Bounds.tex:261`) writes $f_{\mathrm{MHC}} = 2\pi r \xi \exp(-2\pi \int_0^R r\,\xi\,dr)$ with upper limit $R$ rather than $r$, and Eq. (23) (``, `Energy_Bounds.tex:317`) writes $\mathbb{E}[r^\alpha] = 2\pi \int_0^R r^{\alpha+1}\xi \exp(-2\pi \int_0^R r\,\xi\,dr)\,dr$.
- **Discrepancy**: Using a finite cutoff $R$ in both the outer integral and the inner hazard integral yields `mhcLiteralEq23 lam α R`, which strictly underestimates the true $\alpha$-th contact-distance moment for every $\lambda > 0$, $\alpha > -2$, and finite $R \ge 0$.
- **Formalization & repair**: Disproved by `Papers.arxiv_2106_06008.mhc_literal_eq23_lt_true_moment`; the exact moment with the proper $(0, \infty)$ outer domain and $r$-dependent inner hazard integral $\int_0^r u\,\xi(u)\,du$ is proved in `Papers.arxiv_2106_06008.integral_rpow_mul_mhcContactPDF` and `Papers.arxiv_2106_06008.restricted_expected_energy_mhc`.

### 3. Integer-Exponent Poles in Triangular-Lattice Moment Eq. (24) (`Energy_Bounds.tex:320`)

- **Source statement**: Eq. (24) (``, `Energy_Bounds.tex:320`) expresses $\mathbb{E}[r^\alpha]$ for the triangular lattice via $\Gamma(-(\alpha+1)/2)/\Gamma(-\alpha/2)$ and ${}_2F_1(1/2, -(\alpha+1)/2; (1-\alpha)/2; 3/4)$.
- **Discrepancy**: While the transformed expression matches the true moment for non-integer exponents $\alpha > -2$ (including the paper's nominal $\alpha = 3.68$), the Gamma and hypergeometric arguments encounter poles at integer $\alpha$ (for example, at $\alpha = 1$ the paper's formula evaluates via totalized $\Gamma(-1) = 0$ and ${}_2F_1(1/2, -1; 0; 3/4)$ to $4/(3\sqrt{3})\,r_1$, which differs from the true first moment for every $\lambda > 0$).
- **Formalization & repair**: The non-integer identity is proved in `Papers.arxiv_2106_06008.integral_rpow_mul_triContactPDF_eq_paper`, the $\alpha = 1$ discrepancy is proved in `Papers.arxiv_2106_06008.triExpectCDTLiteral_ne_moment_at_one`, and an unconditional pole-free formula valid for all $\lambda > 0$ and all $\alpha > -2$ (via ${}_2F_1(1/2, (\alpha+3)/2; 3/2; 1/4)$ and the $\cos^{-( \alpha + 2)}$ integral) is proved in `Papers.arxiv_2106_06008.integral_rpow_mul_triContactPDF_eq_hypergeometric` and `Papers.arxiv_2106_06008.integral_rpow_mul_triContactPDF_eq_cos_integral`.

### 4. Non-Integrability of $\mathbb{E}[1/h]$ Under Rayleigh Power Fading `h ~ Exp(1)` (`Energy_Bounds.tex:297,304,340`)

- **Source statement**: Section 5.2 (`Energy_Bounds.tex:297`) assumes $h \sim \exp(1)$ (unit-mean exponential fading power, corresponding to Rayleigh amplitude fading) and evaluates Eq. (21) (``, line 304) and Eq. (25) (``, line 340) with $\mathbb{E}[1/h]$ and $\mathbb{E}[\epsilon^*]$ treated as finite expectations.
- **Discrepancy**: Under $h \sim \mathrm{Exp}(1)$, $\int_0^\infty x^{-1} e^{-x}\,dx = +\infty$ due to the $1/x$ singularity near $0$. Hence $h^{-1}$ is not integrable (`Papers.arxiv_2106_06008.not_integrable_inv_expMeasure_one`, `Papers.arxiv_2106_06008.lintegral_inv_expMeasure_one`), and for any positive noise floor $P_N > 0$ and independent positive contact distance $r$ and nonnegative interference $P_I$, both `restrictedEnergyRV` and `minEnergyRV` fail to be integrable (`Papers.arxiv_2106_06008.not_integrable_restrictedEnergyRV_of_expMeasure_one` and `Papers.arxiv_2106_06008.not_integrable_minEnergyRV_of_expMeasure_one`).
- **Formalization & constructive model**: Both Eqs. (21) and (25) and the regularity comparisons (`TRI ≤ MHC ≤ PPP` and intensity monotonicity) are formalized for arbitrary integrable inverse-fading / integrable-energy laws, and instantiated constructively on unit-mean $\mathrm{Gamma}(2, 2)$ (Nakagami-2 power) fading (`Papers.arxiv_2106_06008.gammaTwoFadingMeasure`), where $\mathbb{E}[1/h] = 2$ (`Papers.arxiv_2106_06008.integral_inv_gammaTwoFadingMeasure`), in `Papers.arxiv_2106_06008.cellularProductLaw_restricted_expected_energy`, `Papers.arxiv_2106_06008.unrestricted_expected_energy_tri_le_mhc_le_ppp_gammaTwo_exp`, and `Papers.arxiv_2106_06008.regularity_comparison_joint_witness`.
