# `arXiv:2110.11055v6`: Geometric Convergence of Positive Concave Mappings

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomasz Piotrowski and Renato L. G. Cavalcante, *"The fixed point iteration
of positive concave mappings converges geometrically if a fixed point exists: implications to
wireless systems"* (`arXiv:2110.11055v6`).

## Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems,
corollaries, mathematical remarks, and analytical examples in the paper
(Sections II–IV and Appendix A) inside `namespace Papers.arxiv_2110_11055`, proved with zero `sorry`s
strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no
additional axioms are introduced.

Section V (*Simulations*) reports empirical wireless simulation plots (25 base stations, 400 users,
Hata pathloss with $\rho(M) \approx 0.92$) illustrating Proposition 4 and Section IV-B without new
mathematical statements or proofs. The numerical plots in Sections III-B and V are empirical
illustrations.

## Source & Attribution

- **Title**: *The fixed point iteration of positive concave mappings converges geometrically if a fixed point exists: implications to wireless systems*
- **Author(s)**: Tomasz Piotrowski, Renato L. G. Cavalcante
- **Copyright**: Copyright © 2021 Tomasz Piotrowski, Renato L. G. Cavalcante (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.11055 (`arXiv:2110.11055v6`); DOI: https://doi.org/10.1109/TSP.2022.3207291; arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

The formalization is organized into six modules under `Papers/arxiv_2110_11055/`:

1. [`Papers/arxiv_2110_11055/Defs.lean`](Papers/arxiv_2110_11055/Defs.lean) — Definite norms on `ι → ℝ`, normality constants (Definition 8, Fact 5), geometric/linear convergence (Definition 1), Thompson log-isometry (Definition 6, Remarks 2–3, Corollaries 1–2), contraction predicates (Definition 7), Banach fixed-point convergence (Remark 4), para-contraction (Fact 4), and Yates's theorem (Fact 6).
2. [`Papers/arxiv_2110_11055/AsymptoticSpectrum.lean`](Papers/arxiv_2110_11055/AsymptoticSpectrum.lean) — Leung (2004) strict positivity from monotonicity + strict scalability (Definition 2, Fact 1), asymptotic mapping $f_\infty$ (Definition 3), nonlinear spectral radius $\rho(f_\infty)$ (Definition 4), Oshime/Nussbaum nonlinear eigenpair, fixed-point existence criterion (Fact 2), weak Perron–Frobenius eigenvector for reducible nonnegative matrices, and diagonal similarity invariance.
3. [`Papers/arxiv_2110_11055/LocalContractivity.lean`](Papers/arxiv_2110_11055/LocalContractivity.lean) — Global and local $c$-Lipschitz Thompson contraction characterizations (Lemma 1, Corollary 3), explicit contraction factor `contractionRateFun` monotonicity and boundary limits, local contractivity of positive concave maps on compact sets containing nonempty open sets (Proposition 1, Remark 6), and 1D examples (Examples 1–2).
4. [`Papers/arxiv_2110_11055/GeometricConvergence.lean`](Papers/arxiv_2110_11055/GeometricConvergence.lean) — Global Thompson contractions converging geometrically in arbitrary vector norms (Proposition 2), geometric convergence of arbitrary positive concave fixed-point iterations (Proposition 3), sublinear non-positive concave counterexample (Example 3), positive constant perturbation (Example 4, Remark 7), and spectral radius lower bound $\rho(f_\infty) \le c$ (Proposition 4, Remark 8).
5. [`Papers/arxiv_2110_11055/MimoPowerControl.lean`](Papers/arxiv_2110_11055/MimoPowerControl.lean) — Uplink massive MIMO power control, base-station assignment, and receive beamforming (Section IV-A, Assumption 1), positive concavity, Lemmens–Nussbaum Theorem 5.1.5 boundary-continuous extension (`concavePCContinuousExtension_properties`) and direct compact-beamformer continuity (`mimoMap_continuousOn_of_compact`), Remark 9 (i)–(iv), Remark 10 (i)–(iii), capped power control $\bar{f}$ (Remark 11), and a concrete 2-user uncountable digital unit-sphere witness (`mimoWitnessNet`).
6. [`Papers/arxiv_2110_11055/OfdmaLoad.lean`](Papers/arxiv_2110_11055/OfdmaLoad.lean) — Downlink OFDMA network load coupling (Section IV-B; `OfdmaNetwork`, `ofdmaRate`, `ofdmaMap`), positivity/concavity/continuity of $1 / \log_2(1 + 1/z)$, asymptotic linear map $\mathrm{diag}(p)^{-1} M \mathrm{diag}(p)$ and $\rho(f_\infty) = \rho(M)$, properties (i)–(iv), and concrete `Fin 2` witnesses for subcritical convergence and loads exceeding one (Remark 12).

## Paper-to-Lean Declaration Correspondence

All identifiers live in `namespace Papers.arxiv_2110_11055` (`seq n` indexes 0-based so `seq 0` is paper $x_1$ and `seq n` is paper $x_{n+1}$).

| Paper Reference | Mathematical Statement | Lean Declaration(s) |
| --- | --- | --- |
| Appendix A, Definition 8 | Normality constant $\delta \ge 1$ of $\mathbb{R}_+^k$ | `normalityConstant`, `one_le_normalityConstant`, `le_normalityConstant_mul` |
| Appendix A, Fact 5 | Lemmens–Nussbaum Lemma 2.5.1 bound in arbitrary norms | `seminorm_sub_le_of_thompsonDist`, `norm_sub_le_of_thompsonDist_bound` |
| Appendix A, Fact 6 | Yates's norm convergence of feasible SI iterations | `iterate_tendsto_seminorm`, `iterate_tendsto_seminorm_of_isFixedPt` |
| Section II, Definition 1 | Geometric & linear convergence; linear implies geometric | `ConvergesGeometrically`, `ConvergesLinearly`, `ConvergesGeometricallyMetric`, `ConvergesLinearlyMetric`, `ConvergesLinearly.convergesGeometrically`, `ConvergesLinearlyMetric.convergesGeometricallyMetric` |
| Section II, Definition 2, Fact 1 | Standard interference maps & strict positivity on $\mathbb{R}_+^k$ | `IsSIWithoutPos`, `IsSIWithoutPos.pos_of_mem_nonnegOrthant`, `IsSIWithoutPos.isStandardInterference` |
| Section II, Definition 3 | Asymptotic mapping $f_\infty(x) = \lim_{p\to\infty} p^{-1} f(px)$ | `asymptoticMap`, `tendsto_asymptoticMap`, `asymptoticMap_smul`, `continuousOn_asymptoticMap`, `asymptoticMap_zero_of_bounded`, `le_add_asymptoticMap_of_concave` |
| Section II, Definition 4, Fact 2 | Nonlinear spectral radius $\rho(f_\infty)$, eigenpair, $\mathrm{Fix}(f)\neq\emptyset \iff \rho(f_\infty)<1$, uniqueness | `asymptoticEigenvalues`, `nonlinearSpectralRadius`, `exists_eigenpair_nonlinearSpectralRadius`, `fixedPoint_unique`, `exists_fixedPoint_iff_nonlinearSpectralRadius_lt_one` |
| Section II, Definition 5, Fact 3 | Positive concave mappings are SI mappings | `Optimization.IsPositiveConcave`, `.isStandardInterference` (`PaperLib`) |
| Section II, Definition 6, Remarks 2–3, Corollaries 1–2 | Thompson metric, $\ln$-isometry to $(\mathbb{R}^k, \|\cdot\|_\infty)$, compactness equivalences | `thompsonMaxRatio`, `thompsonDist_eq_log_max_ratio`, `ThompsonPos`, `logIsometry`, `isClosed_preimage_val_iff_isClosed_image_log`, `isCompact_preimage_val_iff_isCompact_vectorNorm`, `isCompact_preimage_val_iff_isClosed_and_isBounded` |
| Section II, Definition 7, Remark 4, Fact 4 | Para-contractions, global/local $c$-Lipschitz contractions, Banach FP, SI para-contractivity | `IsThompsonParaContraction`, `IsThompsonContraction`, `IsLocalThompsonContraction`, `IsThompsonContraction.banach_fixedPoint`, `IsStandardInterference.isThompsonParaContraction` |
| Section III-A, Lemma 1 | Monotone $c$-Lipschitz contraction $\iff \exists c\in[0,1),\ f(\lambda x)\le \lambda^c f(x)$ | `isThompsonContraction_iff_rpow_le`, `exists_isThompsonContraction_iff_exists_rpow_le` |
| Section III-A, Corollary 3 | Local $c$-Lipschitz contraction on compact $U \subset \mathrm{int}(\mathbb{R}_+^k)$ | `exists_max_thompsonDist_of_compact_open`, `isLocalThompsonContraction_of_rpow_le` |
| Section III-A, Proposition 1, Remark 6 | Continuous PC maps are local $c$-contractions with explicit $c(\lambda_0)$ | `contractionRateFun`, `strictMonoOn_contractionRateFun`, `tendsto_contractionRateFun_one`, `tendsto_contractionRateFun_atTop`, `IsPositiveConcave.isLocalThompsonContraction_explicit`, `IsPositiveConcave.isLocalThompsonContraction` |
| Section III-A, Examples 1–2 | $f_1(x)=\tfrac{1}{2}x+\tfrac{1}{2}$ vs. $f_2(x)=x+1$ on $[1/2,3/2]$ | `exampleEx11`, `exampleEx12` |
| Section III-B, Proposition 2 | Global Thompson contraction $\implies$ geometric convergence in any norm | `convergesGeometrically_of_thompsonDist_le`, `isThompsonContraction_convergesGeometrically` |
| Section III-B, Proposition 3 | Continuous PC map with fixed point converges geometrically in any norm | `local_thompsonContraction_convergesGeometrically`, `isPositiveConcave_convergesGeometrically`, `isPositiveConcave_convergesGeometrically_of_spectralRadius_lt_one` |
| Section III-B, Examples 3–4, Remark 7 | Nonnegative concave sublinear counterexample $g$, perturbation $g+\varepsilon$, $\mathrm{Fix}(g)=[0,2]$ vs. singleton | `fexFun`, `fexMap`, `gexFun`, `gexDeriv`, `gexDeriv2`, `gexMap`, `gexPerturbed`, `fexMap_properties`, `gexFun_hasDerivAt_and_concaveOn`, `gexMap_properties`, `gexPerturbed_properties`, `exampleLinear_oneThousandth` |
| Section III-C, Proposition 4, Remark 8 | Spectral radius lower bound $\rho(f_\infty)\le c$ and consistency across Propositions 1, 3, and 4 | `iterate_sub_fixedPoint_lower_bound`, `nonlinearSpectralRadius_le_localContractionFactor`, `localContractionFactor_consistency_remark` |
| Section IV-A, Assumption 1 | MIMO SINR optimization, equality at optimum, $\mathrm{Fix}(f)$ equivalence, $f(x)\ge f(0)>0$, PC + Lemmens–Nussbaum Theorem 5.1.5 extension | `MimoNetwork`, `mimoSinr`, `mimoMap`, `MimoArgmaxAssumption`, `MimoFeasible`, `MimoOptimal`, `exists_isLeast_mimoTerm`, `mimoFeasible_iff_le`, `mimoOptimal_eq_target`, `mimoConstraint_eq_iff_fixedPoint`, `mimoMap_ge_zero_apply_pos`, `mimoMap_isPositiveConcave`, `mimoOptimal_iff_fixedPoint`, `concavePCContinuousExtension`, `concavePCContinuousExtension_properties`, `mimoMap_continuousOn_of_compact` |
| Section IV-A, Remarks 9–11 | Uniqueness, $\rho<1$ criterion, global geometric convergence, neighborhood rate, capped $\bar{f}$ with $\rho(\bar{f}_\infty)=0$, 2-user witness | `mimo_advantages`, `mimo_compact_neighborhood_rate`, `mimo_advantages_of_compact`, `mimoCappedMap`, `mimoCappedMap_properties`, `mimoWitnessNet`, `mimoWitnessNet_properties` |
| Section IV-B, Remark 12 | OFDMA load mapping PC/continuity, $f_\infty = \mathrm{diag}(p)^{-1}M\mathrm{diag}(p)$, properties (i)–(iv), load $>1$ witness | `OfdmaNetwork`, `ofdmaRate`, `ofdmaMap`, `ofdmaMatrix`, `invLogOneAddInv_concaveOn`, `ofdmaMap_isPositiveConcave`, `ofdmaMap_continuousOn`, `ofdmaMap_asymptoticMap`, `ofdmaMap_nonlinearSpectralRadius_eq`, `ofdmaMap_fixedPoint_unique`, `ofdmaMap_exists_fixedPoint_iff`, `ofdmaMap_iterate_tendsto`, `ofdmaMap_localContraction_and_convergesGeometrically`, `ofdmaMap_convergesGeometrically`, `ofdmaFinTwoNet`, `ofdma_finTwo_subcritical_witness`, `ofdma_load_exceeds_one_remark_witness` |

## Formalization Notes

All statements in the paper are formalized faithfully without substantive mathematical divergences. Two minor implicit domain conventions are made explicit in the Lean statements:

- **Example 3 (`fexMap_properties`)**: In the sublinear convergence statement for $f(x) = 4/(1+e^{2-x})$ to its unique fixed point $x^\star = 2$, the theorem explicitly assumes $x_1 > 2$ (`2 < x₁ 0`), matching the paper's comparison with $g$ for $x_1 > 2$ and excluding the fixed point $x_1 = 2$ where the error is identically zero.
- **Section IV-B (`OfdmaNetwork.d_pos`)**: The `OfdmaNetwork` structure explicitly requires strictly positive user traffic demands (`∀ u, 0 < d u`), making explicit the positivity condition under which each coordinate of the OFDMA load-coupling mapping is strictly positive.
