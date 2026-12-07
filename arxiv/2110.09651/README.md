# Formalization of *Estimating the Arc Length of the Optimal ROC Curve and Lower Bounding the Maximal AUC* (`arXiv:2110.09651v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, algorithms, and concrete examples from Song Liu, *"Estimating the Arc Length of the Optimal ROC Curve and Lower Bounding the Maximal AUC"* (`arXiv:2110.09651v3`), constructed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2110_09651`.

## Formalization Notes

Source: Song Liu, *"Estimating the Arc Length of the Optimal ROC Curve and Lower Bounding the Maximal AUC"*, `arXiv:2110.09651v3` (`neurips_2022.tex`).

1. **Section 4.1 (`arXiv:2110.09651v3`, `neurips_2022.tex` line 449) — Sign of the additive constant in the Fenchel conjugate of the ROC divergence generator.**
   - *Source statement*: For $g(z) = \sqrt{z^2 + 1} - \sqrt{2}$ on $[0, \infty)$, line 449 states the convex conjugate $g'(z') = -\sqrt{1 - z'^2} - \sqrt{2}$ for $z' \in [0, 1]$.
   - *Discrepancy and repair*: Since $g(z)$ subtracts $\sqrt{2}$, the Legendre–Fenchel transform $\sup_{z \ge 0} (z' z - (\sqrt{z^2 + 1} - \sqrt{2}))$ equals $-\sqrt{1 - z'^2} + \sqrt{2}$ (which matches the $-\sqrt{2}$ subtraction on the left-hand side of the dual representation).
   - *Lean witness and repair*: [`VariationalTvBound.lean`](Papers/arxiv_2110_09651/VariationalTvBound.lean) proves the exact conjugate identity `rocDivConjugate_eq_sSup` (`-\sqrt{1 - z'^2} + \sqrt{2}`) and separates the two expressions at $z' = 1 / \sqrt{2} \in [0, 1]$ in `rocDivConjugate_witness_ne_paper` ($-3 / \sqrt{2} < 1 / \sqrt{2}$).

2. **Section 4.1 Proposition 2 (`arXiv:2110.09651v3`, `neurips_2022.tex` line 491) — Domain restriction `(0, 1]` for the lower-bound parameter $a$.**
   - *Source statement*: Proposition 2 writes the lower bound with $\max_{a \in [0, 1]} \frac{2}{\pi} \left[ \frac{\operatorname{arc}(\mathrm{ROC}^*) - 2\sqrt{1 - a^2}}{a} + \arccos(a) - \arcsin(a) \right]$.
   - *Discrepancy and repair*: At $a = 0$, the denominator $a$ vanishes; in Lean (`div_zero`), the fraction evaluates to $0$ and the right-hand side evaluates to $\frac{2}{\pi} \cdot \arccos(0) = 1$, which exceeds $\mathrm{TV}(\mathbb{P}_+, \mathbb{P}_-) / 2$ whenever $\mathrm{TV} / 2 < 1$. [`VariationalTvBound.lean`](Papers/arxiv_2110_09651/VariationalTvBound.lean) restricts the domain to $a \in (0, 1]$ (`lower_bound_le_half_tvDist_of_mem_Ioc`, `sSup_lower_bound_le_half_tvDist`).

3. **Section 4.3 Theorem 1 (`arXiv:2110.09651v3`, `neurips_2022.tex` line 730) — Inverted radius upper bound.**
   - *Source statement*: Theorem 1 (line 730) states the upper condition on $\delta_{n_{\min}}$ as $\delta_{n_{\min}} \le 4 / \max(B_+, B_-)$, whereas Appendix E (line 1284) uses $\delta \le \{4 \max(B_+, B_-)\}^{-1}$ (i.e., $(4 \max(B_+, B_-))^{-1}$).
   - *Discrepancy and repair*: For every $M > 0$, $(4M)^{-1} < 4/M$ by a factor of $16$. Theorem 1's convergence rate $\|\hat{v} - v^*\|_{\mathcal{H}} = O_p(n_{\min}^{-\beta / 4})$ for all $\beta \in (0, 1]$ holds cleanly directly under Assumptions 1–3 (`empiricalArcEstimator_rate_of_hasLocalInteriorRegion`, with no extra upper bound on $\delta_{n_{\min}}$ required) without using the local Hessian-difference step in Appendix E.
   - *Lean witness*: [`RkhsCounterexamples.lean`](Papers/arxiv_2110_09651/RkhsCounterexamples.lean) establishes the algebraic separation `inv_four_mul_lt_four_div` and instantiates it in `thmBase_radius_bound_discrepancy` on the two-point `Bool` model (`boolTwoMeasure`, `boolTwoFeature`, `boolTwoTarget`, which satisfies Assumptions 1–3) at $\lambda = 1 / 200$ and $\delta = 1 / 2$: $(4 \max(\|b_+\|, \|b_-\|))^{-1} < 1 / 2 \le 4 / \max(\|b_+\|, \|b_-\|)$.

4. **Appendix E (`arXiv:2110.09651v3`, `neurips_2022.tex` lines 1263–1288) — Local Hessian-difference inequality $a \le \|\tilde{u}\|^2 / 2$.**
   - *Source claim*: Letting $\tilde{s} = (\boldsymbol{\Sigma}_{v^*} + \lambda \mathbf{I})^{-1} \tilde{u}$ and $a = \langle \tilde{s}, (\boldsymbol{\Sigma}_{v^*} - \boldsymbol{\Sigma}_{\bar{v}}) \tilde{u} \rangle$, lines 1263–1288 claim that $\delta \le \{4 \max(B_+, B_-)\}^{-1}$ implies $a \le \|\tilde{u}\|^2 / 2$, bounding $\langle \tilde{s}, (\boldsymbol{\varphi}(\mathbf{x}) \otimes \boldsymbol{\varphi}(\mathbf{x})) \tilde{u} \rangle = \langle \tilde{s}, \boldsymbol{\varphi}(\mathbf{x}) \rangle \langle \boldsymbol{\varphi}(\mathbf{x}), \tilde{u} \rangle$ without absolute values inside the expectation and exchanging $\langle \tilde{u}, \cdot \rangle$ outside.
   - *Discrepancy and repair*: In a 2-dimensional RKHS, directional differences of $\sin\langle v, \boldsymbol{\varphi}(\mathbf{x}) \rangle$ and $\cos\langle v, \boldsymbol{\varphi}(\mathbf{x}) \rangle$ can change signs across points so that $a > \|\tilde{u}\|^2 / 2$ even when **all** standing assumptions of Theorem 1 and Appendix E hold simultaneously: Assumption 1 (`IsStationaryScoreTarget`), Assumption 2 (`HasLocalInteriorRegion`), Assumption 3 (`InHessianRangePow ... 1`), $\|\boldsymbol{\varphi}(\mathbf{x})\| \le 1$, $\overline{B}(v^*, \delta)$ contained in the sample feasibility set, and $\delta \le (4 \max(B_+, B_-))^{-1}$. The amended Theorem 1 proof in [`RkhsConvergence.lean`](Papers/arxiv_2110_09651/RkhsConvergence.lean) (`empiricalArcEstimator_rate_of_hasLocalInteriorRegion`, `empiricalArcEstimator_rate_le_half`) avoids lines 1263–1288 via global trigonometric curvature (`inner_gradEmpiricalArcLoss_sub_ge_half_empHessianOp`) and empirical rank-one concentration.
   - *Lean witness*: [`RkhsHessianCounterexample.lean`](Papers/arxiv_2110_09651/RkhsHessianCounterexample.lean) constructs an explicit 4-point misspecified RKHS model (`fourPointPosMeasure`, `fourPointNegMeasure`, `fourPointFeature`, `fourPointTarget`) satisfying Assumptions 1, 2, and 3 and proves `exists_appE_hessianDiff_gt_half_normSq`: $a > \|\tilde{u}\|^2 / 2$ holds both at the midpoint $\alpha = 1 / 2$ and for every mean-value parameter $\alpha \in [0, 1]$ solving the Appendix E MVT equation.

5. **Appendix E (`arXiv:2110.09651v3`, `neurips_2022.tex` line 1378) — Interiority of the ball-constrained minimizer $\tilde{v}$ from $\|\tilde{u}\| = o_p(1)$.**
   - *Source claim*: Line 1378 deduces from $\|\tilde{u}\| = o_p(1)$ and $\delta_{n_{\min}} \ge K n_{\min}^{-\beta / 4}$ ($K > 0$) that $\tilde{v}$ lies strictly in the interior of $\mathcal{H}^* = \{v : \|v - v^*\| \le \delta_{n_{\min}}\}$ with high probability for sufficiently large $n_{\min}$.
   - *Discrepancy and repair*: Since $\delta_{n_{\min}}$ shrinks at rate $n_{\min}^{-\beta / 4}$ while $\|\tilde{u}\|$ can itself be $\Theta(n_{\min}^{-\beta / 4})$ with leading constant strictly larger than $K$, $\|\tilde{u}\| = o_p(1)$ does not prevent $\tilde{v}$ from lying on the boundary sphere $\|v - v^*\| = \delta_{n_{\min}}$. The repaired proof of Theorem 1 in [`RkhsConvergence.lean`](Papers/arxiv_2110_09651/RkhsConvergence.lean) (`empiricalArcEstimator_rate_of_hasLocalInteriorRegion`) extracts a uniform positive interior radius $r_0 > 0$ from `HasLocalInteriorRegion` via Borel–Cantelli / product-measure probability $1$ together with an unconditional $O_p(n_{\min}^{-1/8})$ slow rate (`empiricalArcEstimator_energy_and_slow_rate`) to place the unconstrained estimator inside $B(v^*, r_0)$ with probability approaching $1$.
   - *Lean witness*: [`RkhsCounterexamples.lean`](Papers/arxiv_2110_09651/RkhsCounterexamples.lean) (`exists_appE_constrained_minimizer_boundary_whp`) proves on `boolTwo*` ($\beta = 1$, $T = 1$, $K = 1$, $\lambda_n = n^{-1/4}$, $\delta_n = n^{-1/4}$) that the sharp line 1284 radius bound holds while the constrained minimizer satisfies $\|\tilde{v} - v^*\| = \delta_{n_{\min}}$ with probability at least $1 - \varepsilon$ for all large $n_+, n_-$.

6. **Appendix I Lemma 2 (`arXiv:2110.09651v3`, `neurips_2022.tex` line 1418) — Omitted scaling constant in the empirical gradient tail bound.**
   - *Source statement*: Lemma 2 states $\mathbb{P}(\|\nabla_v \ell(v^*)\|_{\mathcal{H}} > \delta) \le 4 \exp(-n_{\min} \delta^2 / B^2)$ whenever $\mathbb{E}[\nabla_v \ell(v^*)] = 0$ and $\|\boldsymbol{\varphi}(\mathbf{x})\|_{\mathcal{H}} \le B$, whereas lines 1429–1437 bound $\mathbb{P}(\|a + b\| > 2\delta)$ by $4 \exp(-C n_{\min} \delta^2 / B^2)$ with an unspecified Hilbert-space Hoeffding constant $C$ and without adjusting for the halving $2\delta \mapsto \delta$.
   - *Discrepancy and repair*: Without the Hoeffding scaling constant and the $1 / 4$ halving factor, the unit-constant exponent in line 1418 can be strictly smaller than the empirical gradient exceedance probability even under Assumptions 1–3. Replacing the exponent constant $1$ by $1 / 128$ yields a universally valid concentration bound derived from Hilbert-space vector Bernstein concentration (`gradEmpiricalArcLoss_tail_le`, `gradEmpiricalArcLoss_ge_tail_le`).
   - *Lean witness*: [`RkhsConcentration.lean`](Papers/arxiv_2110_09651/RkhsConcentration.lean) (`exists_gradEmpiricalArcLoss_tail_gt_paper_bound`) constructs an explicit 2-point `Bool` witness (`boolTwoMeasure`, unit-norm features, $B = 1$, satisfying Assumptions 1–3) at $n_+ = n_- = 10$ and $\delta = 135 / 100$ whose exact tail probability strictly exceeds $4 \exp(-n_{\min} \delta^2 / B^2)$.

## Source & Attribution

- **Title**: *Estimating the Arc Length of the Optimal ROC Curve and Lower Bounding the Maximal AUC*
- **Author(s)**: Song Liu
- **Copyright**: Copyright © 2021 Song Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.09651 (`arXiv:2110.09651v3`, submitted 2021-10-18; source TeX `neurips_2022.tex` + `notation_song.tex`); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: All formalizable compiled mathematical statements up to `\end{document}` of `neurips_2022.tex` (`arXiv:2110.09651v3`) are formalized (Propositions 1–6, Assumptions 1–3, Lemma 2, Theorem 1, Algorithm 1, Equations (1)–(15), and Appendices A–J). Empirical experiments on CIFAR-10 and timing plots (Sections 6.1–6.2 and Appendix K) are non-theorem experimental sections; commented-out draft passages are excluded.
- **Discrepancies & repairs**: Six mathematical statement/proof discrepancies identified in `arXiv:2110.09651v3` are documented with explicit counterexamples and amended theorems in `## Formalization Notes`.
  - In particular, Theorem 1 is proved for all `β ∈ (0, 1]` directly under the paper's actual Assumptions 1–3 (`empiricalArcEstimator_rate_of_hasLocalInteriorRegion`), as well as unconditionally under Assumptions 1 and 3 for `β ∈ (0, 1 / 2]` (`empiricalArcEstimator_rate_le_half`) and under Proposition 4's uniform interior margin `[R₁, R₂] ⊆ (0, π / 2)` (`empiricalArcEstimator_rate_of_Icc_arctan`), bypassing the invalid local Hessian-difference inequality and constrained-ball boundary step in Appendix E.
  - Proposition 5 (`prop_auc_star`) makes explicit the atomless (`NullSingletonClass`) scope required for continuous score differentiation (Section 5.2 line 892), accompanied by a concrete discrete breakdown witness (`discrete_mixture_crossProduct_gap_witness`).

## Section-to-Module Mapping

| Source Section / Label | Key Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Sec. 2.2–2.3 (Eq. (1), Prop. 1), App. A | Survival `ProbabilityTheory.survivalFun`, ROC curve, AUC bridge, arc-length formula, Prop. 1 `[\sqrt{2}, 2]` bounds, `rocDivGenerator` & `fDiv` | [`RocArcLength.lean`](Papers/arxiv_2110_09651/RocArcLength.lean) |
| Sec. 3.1–3.2 (Eqs. (3)–(4)), Eq. (6) | Data-processing inequality, level-set & pushforward likelihood-ratio invariance, optimal ROC slope | [`RocDivergence.lean`](Papers/arxiv_2110_09651/RocDivergence.lean) |
| App. B (Prop. 6) | Concavity of `ROC*`, Neyman–Pearson domination, Archimedes arc-length extremality (Prop. 6), 1D/2D Gaussian witnesses | [`OptimalRocExtremality.lean`](Papers/arxiv_2110_09651/OptimalRocExtremality.lean) |
| Sec. 4.1 (Eq. (5), Prop. 2), App. C | Fenchel conjugate of `rocDivGenerator`, Eq. (5) variational dual, Prop. 2 TV upper/lower bounds | [`VariationalTvBound.lean`](Papers/arxiv_2110_09651/VariationalTvBound.lean) |
| Sec. 4.2 (Eqs. (7)–(8)) | Empirical RKHS loss, feasibility set, strong convexity, unique estimator, representer property, Fréchet gradient & Hessian | [`RkhsObjective.lean`](Papers/arxiv_2110_09651/RkhsObjective.lean) |
| Sec. 4.3 (Assumptions 1–3, Props. 3–4), App. D, F, G, J | Population gradient & compact self-adjoint Hessian operator, Props. 3–4, spectral range condition, log-ratio objective, `boolTwo*` witness | [`RkhsPopulation.lean`](Papers/arxiv_2110_09651/RkhsPopulation.lean) |
| App. I (Lemma 2) | Amended Lemma 2 Hilbert-space gradient tail bound (`1 / 128` constant), unscaled-constant counterexample, rank-one/Hessian concentration | [`RkhsConcentration.lean`](Papers/arxiv_2110_09651/RkhsConcentration.lean) |
| Sec. 4.2–4.3, App. E | KKT variational inequality, interior stationarity, global trig curvature & Taylor remainder | [`RkhsCurvature.lean`](Papers/arxiv_2110_09651/RkhsCurvature.lean) |
| Sec. 4.3 (Theorem 1), App. E | Spectral resolvent bounds and Theorem 1 `O_p(n_{\min}^{-\beta / 4})` rates for `β ∈ (0, 1]` directly under Assumptions 1–3 | [`RkhsConvergence.lean`](Papers/arxiv_2110_09651/RkhsConvergence.lean) |
| Sec. 4.3, App. E | Closed-ball KKT optimality, Sec. 4.3 vs App. E radius-bound witness, App. E boundary-activity `o_p(1)` counterexample | [`RkhsCounterexamples.lean`](Papers/arxiv_2110_09651/RkhsCounterexamples.lean) |
| App. E (lines 1263–1288) | 4-point misspecified RKHS model (Assumptions 1–3) refuting `a ≤ ‖ũ‖² / 2` under `δ ≤ (4 max(B₊, B₋))⁻¹` | [`RkhsHessianCounterexample.lean`](Papers/arxiv_2110_09651/RkhsHessianCounterexample.lean) |
| Sec. 5.1–5.2 (Eqs. (10), (10b), (11)) | Optimal AUC variational characterization, Eq. (10)/(10b) surrogates, α-mixture parameterization, Eq. (11), discrete tie-gap witness | [`AucOptimalMixture.lean`](Papers/arxiv_2110_09651/AucOptimalMixture.lean) |
| Sec. 5.2 (Prop. 5, Eq. (12)), App. H | Proposition 5 (`AUC* = (√2 / 2) A + 1 / 2`), cross-product factorization, 1D Gaussian witness | [`AucVariational.lean`](Papers/arxiv_2110_09651/AucVariational.lean) |
| Sec. 5.2 (Alg. 1, Eq. (13)), Sec. 6.3 | Algorithm 1 two-step weighted RKHS solver, sorted-rank empirical CDF identity, `Bool` witness | [`AucLowerBound.lean`](Papers/arxiv_2110_09651/AucLowerBound.lean) |
| Sec. 6.3 (Eq. (15)) | Ying et al. squared AUC surrogate variance-mean decomposition, AUC lower bound, empirical unbiasedness, Gaussian witness | [`YingSurrogate.lean`](Papers/arxiv_2110_09651/YingSurrogate.lean) |

## Canonical Shared Carriers Reused

- `ProbabilityTheory.survivalFun`, `survivalFun_def`, `antitone_survivalFun`, `measurable_survivalFun`, `rightContinuous_survivalFun`, `tendsto_survivalFun_atBot`, `tendsto_survivalFun_atTop`, `survivalFun_eq_measureReal_Ioi`, `continuous_survivalFun_of_noAtoms` (`PaperLib.Statistics.Survival.Defs`)
- `InformationTheory.fDiv`, `fDiv_map_le` (`PaperLib.InformationTheory.FDivergence.Basic`)
- `ProbabilityTheory.genInvSurvival`, `genInvSurvival_one_sub_cdf` (`PaperLib.Probability.Cdf.SurvivalInverse`)
- `ProbabilityTheory.rocIndicator`, `empiricalTpr`, `empiricalFpr`, `empiricalAuc`, `distributionalAuc` (`PaperLib.Statistics.Classification.RocAuc`)
- `ProbabilityTheory.empiricalCdfOfFintype` (`PaperLib.Statistics.Nonparametric.EmpiricalCdf`)
- `ProbabilityTheory.npTest`, `IsRandomizedTest`, `testPower`, `npTest_excess_power_le` (`PaperLib.Probability.Decision.NeymanPearson`)
- `ProbabilityTheory.iIndepFun.measureReal_norm_average_sub_mean_ge_le` (`PaperLib.Probability.Concentration.VectorBernstein`)
- `HilbertBasis.spectralMultiplier`, `HilbertBasis.spectralPow`, `HilbertBasis.InSpectralSpace` (`PaperLib.Analysis.InnerProductSpace.SpectralScale`)
- `RKHS`, `RKHS.kerFun`, `RKHS.sampleSubspace` (`PaperLib.Analysis.PositiveDefinite.Aronszajn`)
- `tvDist`, `etvDist` (`TauCeti.MeasureTheory.Measure.TotalVariation.Basic`)
- `TauCeti.Probability.Cdf.Density`, `TauCeti.Probability.Density`, `TauCeti.Analysis.InnerProductSpace.Spectrum`
