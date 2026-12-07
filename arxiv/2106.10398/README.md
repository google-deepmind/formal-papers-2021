# On the Bimodal Gumbel Model with Application to Environmental Data

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **arXiv:2106.10398v1** (*On the bimodal Gumbel model with application to environmental data*, `BGumbel-Arxiv.tex`, lines 1–2037).

## Formalization Notes

All line numbers and labels below refer strictly to the compiled text of `BGumbel-Arxiv.tex` (`arXiv:2106.10398v1`, lines 1–2037 ending at `\end{document}`). All counterexamples are verified in Lean 4 on the canonical bimodal Gumbel measure and density satisfying every standing parameter assumption (`0 < σ`, `μ, δ ∈ ℝ`).

---

### 1. Sign Discrepancy in the Closed-Form CDF (Eq. (2.3))

- **Source location**: Section 2 (Eq. (2.3), lines 260–287) and Subsection 3.1 (lines 375–381).
- **Note**: In Eq. (2.3), the second numerator carries `+ 2δ(1 - δμ)` in front of `{(x - μ) exp(-exp(-((x - μ)/σ))) - σ Γ(0, exp(-((x - μ)/σ)))}`. Expanding `F_BG(x) = (2 F_G(x) - 2δ E[Y 1_{Y ≤ x}] + δ² E[Y² 1_{Y ≤ x}]) / Z_δ` using `E[Y 1_{Y ≤ x}] = μ exp(-a) + ((x - μ) exp(-a) - σ Γ(0, a))` and the `i = 1` term of `E[Y² 1_{Y ≤ x}]` yields coefficient `-2δ + 2δ²μ = -2δ(1 - δμ)`, not `+2δ(1 - δμ)`.
- **Lean counterexample**: In [Basic.lean](Papers/arxiv_2106_10398/Basic.lean), `bgCDFPrinted` defines the printed formula Eq. (2.3), `bgCDFPrinted_sub_cdf_bgMeasure` evaluates the exact discrepancy `4δ(1 - δμ)[(x - μ)e^{-a} - σΓ(0, a)] / Z_δ`, and `bgCDFPrinted_lt_cdf_bgMeasure_at_zero` proves `bgCDFPrinted 0 1 1 0 < cdf (bgMeasure 0 1 1) 0` at `(μ, σ, δ, x) = (0, 1, 1, 0)`.
- **Formalized statement**: `cdf_bgMeasure_eq` in [Basic.lean](Papers/arxiv_2106_10398/Basic.lean) proves the corrected CDF identity with `- 2δ(1 - δμ)` for all `0 < σ` and `μ, δ, x ∈ ℝ`.

---

### 2. Weighted Gumbel CDF (Eq. (3.3)) and Stochastic Representation (Proposition 3.1 / Eq. (3.4))

- **Source location**: Subsection 3.2 (lines 431–543).
- **Discrepancies**:
  1. **Odd-order weighted Gumbel formula (Eq. (3.3), lines 431–440) and zero-mean degeneracy**: When `k = 1`, the weight function `y ↦ y` takes both signs on `ℝ`, so `F_{Y_1}(x) = E[Y 1_{Y ≤ x}] / E[Y]` is not a cumulative distribution function: at `x = 0`, `weightedGumbelCDFExpr 1 μ σ 0 < 0` whenever `μ + σγ > 0` (`weightedGumbelCDFExpr_one_lt_zero_of_pos_mean`; witness `weightedGumbelCDFExpr_one_lt_zero` at `(0, 1, 0)`), and `1 < weightedGumbelCDFExpr 1 μ σ 0` whenever `μ + σγ < 0` (`one_lt_weightedGumbelCDFExpr_one_of_neg_mean`; witness `one_lt_weightedGumbelCDFExpr_one` at `(-1, 1, 0)`). Hence for every `σ > 0` with `μ + σγ ≠ 0`, no Borel probability measure on `ℝ` has CDF `weightedGumbelCDFExpr 1 μ σ` (`not_exists_probMeasure_cdf_eq_weightedGumbelCDFExpr_one_of_ne`). Moreover, when `μ + σγ = 0` (for example `(μ, σ) = (-γ, 1)`), the denominator `E[Y]` vanishes so the weighted-CDF sum `p₁ F_{Y_0} + p₂ F_{Y_1} + p₃ F_{Y_2}` omits the linear term and strictly underestimates `cdf (bgMeasure (-γ) 1 1) 0` (`weightedGumbelCDFExpr_one_denom_zero_counterexample`).
  2. **Printed variable `T` and Proposition 3.1 / Eq. (3.4) (lines 451–486)**: Equation (line 454) defines `T = ∑_{k=1}^3 (1/k) Y_{k-1} δ_{W,k} δ_{W,l}` with an unbound index `l ∈ {1, 2, 3}`. Whenever `W ≠ l`, `T` evaluates to `0` (`printedStochasticT_eq_zero_of_ne`), so `P(W T = 0) ≥ 1 - P(W = l) > 0` whenever `W` assigns positive mass to `{1, 2, 3}` (in particular, under the stated regime `[δ > 0, μ + σγ < 0]` or `[δ < 0, μ + σγ > 0]`). Since `bgMeasure μ σ δ {0} = 0`, `W T` never has law `bgMeasure μ σ δ`.
- **Lean counterexamples**: In [StochasticRep.lean](Papers/arxiv_2106_10398/StochasticRep.lean), `not_exists_probMeasure_cdf_eq_weightedGumbelCDFExpr_one`, `not_exists_probMeasure_cdf_eq_weightedGumbelCDFExpr_one_of_ne`, `weightedGumbelCDFExpr_one_denom_zero_counterexample`, `not_hasLaw_mul_printedStochasticT`, and `not_hasLaw_mul_printedStochasticT_at_neg_one` (at `(μ, σ, δ) = (-1, 1, 1)`).
- **Amended theorems**:
  - `cdf_bgMeasure_eq_weighted_comb` proves the algebraic CDF identity under the explicit nonzero-mean guard `μ + σγ ≠ 0`, while `isProbabilityMeasure_weightedGumbelSqMeasure` and `cdf_weightedGumbelSqMeasure_eq` formalize `Y_2` as a genuine probability measure.
  - Because `(1 - δx)² + 1 = 1 + (1 - δx)²` splits into two nonnegative terms, `bgMeasure μ σ δ` is an exact two-component mixture of `gumbelMeasure μ σ` (weight `1/Z_δ`) and the quadratic-tilted probability measure `bgQuadTiltedMeasure μ σ δ` (weight `(Z_δ - 1)/Z_δ`) for **all** `0 < σ` and `μ, δ ∈ ℝ`: `isProbabilityMeasure_bgQuadTiltedMeasure`, `bgMeasure_eq_finiteMixtureMeasure`, `cdf_bgMeasure_eq_two_mixture`, `hasLaw_bgMeasure_of_finiteMixture`, and the canonical product-space witness `exists_bgMeasure_finiteMixture_rep` in [StochasticRep.lean](Papers/arxiv_2106_10398/StochasticRep.lean).

---

### 3. Generalized Pareto Shape Parameter Restriction in Subsection 3.3

- **Source location**: Subsection 3.3 (Klugman tail rate comparison chain).
- **Note**: The tail rate comparison chain in Subsection 3.3 states `τ_{GenPareto(α, σ, ξ)} = 0` without restricting the shape parameter `ξ`. However, this vanishing tail rate holds specifically for the heavy-tailed regime `0 < ξ`: at `ξ = 0`, the Generalized Pareto distribution reduces to a shifted exponential distribution with Klugman rate `1/σ ≠ 0`, and for `ξ < 0`, the distribution has bounded upper support so the `x → +∞` tail limit does not apply.
- **Formalized statement**: `tendsto_neg_deriv_log_generalizedParetoPDFReal` and `klugmanRate_comparisons` in [StochasticRep.lean](Papers/arxiv_2106_10398/StochasticRep.lean) include the explicit hypothesis `0 < ξ`.

---

### 4. Mode Sufficiency and Derivative Formula `g'(x)` / Set `D`

- **Source location**: Subsection 3.4, Proposition 3.2 (line 609), set `D` (lines 715–723), and derivative `g'(x)` (lines 735–744).
- **Discrepancies**:
  1. **Proposition 3.2 sufficiency (line 609)**: States that `x ∈ ℝ` is a mode *if* `g(x) = 0`. Since `f'_BG(x) = f_BG(x) g(x)` and `f_BG(x) > 0`, `g(x) = 0` is necessary for a local maximum (`isLocalMax_bgPDFReal_implies_bgLogDeriv_eq_zero`) but holds at local minima as well: for `(μ, σ, δ) = (1, 1, 2) ∈ C`, the middle root `r₂ ∈ (1/4, 1/2)` satisfies `g'(r₂) > 0` and is a strict local minimum, not a local or global mode.
  2. **Omitted denominator square in `g'(x)` and `D` (lines 715–723, 735–744)**: Differentiating `-2δ(1 - δx) / ((1 - δx)² + 1)` yields `+2δ²(1 - (1 - δx)²) / ((1 - δx)² + 1)²`, whereas lines 717–718 and 742–743 omit the square on `((1 - δx)² + 1)²`. Consequently, the printed set `D` (`DSet`) strictly contains the true positivity set `{x | (μ, σ, δ) ∈ C ∧ 0 < g'(x)}` (`DSetTrue`): at `(μ, σ, δ, x) = (1, 1, 2, 9/10)`, `9/10 ∈ DSet 1 1 2` while `g'(9/10) < 0`.
- **Lean counterexamples**: In [BimodalityHazard.lean](Papers/arxiv_2106_10398/BimodalityHazard.lean), `exists_root_one_one_two_isLocalMin_not_isLocalMax`, `nine_tenths_mem_DSet_one_one_two`, `bgLogDerivDerivTrue_one_one_two_nine_tenths_neg`, `nine_tenths_notMem_DSetTrue_one_one_two`, and `deriv_bgLogDeriv_one_one_two_nine_tenths_neg`.
- **Amended theorems**: `hasDerivAt_bgLogDeriv` proves the exact derivative `bgLogDerivDerivTrue`, `DSetTrue_subset_DSet` proves `DSetTrue ⊆ DSet`, and `unique_roots_of_mem_CSet` together with `bgPDFReal_bimodal` establish global uniqueness of the three critical points `r₁ < r₂ < r₃` and bimodality assuming only `(μ, σ, δ) ∈ CSet` (without needing `r₂ ∈ D`), instantiated at `(1, 1, 2)` in `bgPDFReal_one_one_two_bimodal`.

---

### 5. Hazard Rate Monotonicity Item 2

- **Source location**: Subsection 3.5, Proposition 3.5 item 2 (line 816, proof lines 823–831).
- **Note**: Item 2 states that the hazard rate function `H_BG(x; μ, σ, δ) = f_BG(x) / (1 - F_BG(x))` is decreasing on `D` (appealing to Glaser (1980) with `η(x) = -f'_BG(x)/f_BG(x) = -g(x)`). However, on `[r₂, r₃]` the density `f_BG` is strictly increasing while `1 - F_BG` is strictly decreasing and positive, so Item 1 itself forces `H_BG` to be strictly *increasing* on `[r₂, r₃]`. For `(μ, σ, δ) = (1, 1, 2)`, the interval `[1/2, 3/4]` lies inside both `DSetTrue 1 1 2 ⊆ DSet 1 1 2` and `[r₂, r₃]`, giving `H_BG(1/2) < H_BG(3/4)` and giving a counterexample to decreasing monotonicity on both `DSet 1 1 2` and `DSetTrue 1 1 2`.
- **Lean counterexamples**: In [BimodalityHazard.lean](Papers/arxiv_2106_10398/BimodalityHazard.lean), `bgHazard_one_one_two_half_lt_three_quarters`, `not_antitoneOn_bgHazard_DSet`, and `not_antitoneOn_bgHazard_DSetTrue`.
- **Amended theorems**: `bgHazard_strictMonoOn_of_mem_CSet`, `strictMonoOn_bgHazard_Iic_r1`, and `strictMonoOn_bgHazard_Icc_r2_r3` in [BimodalityHazard.lean](Papers/arxiv_2106_10398/BimodalityHazard.lean) establish Item 1 (`H_BG` strictly increasing on `(-∞, r₁]` and `[r₂, r₃]`) for every `(μ, σ, δ) ∈ CSet`.

---

### 6. Section 5 Partial Derivatives, `D_{u,v}`, Hessian, and Fisher Information Matrix

- **Source location**: Section 5 (lines 1392–1615).
- **Discrepancies**:
  1. **First-order partials of `Z_δ` (lines 1394, 1401)**: `∂Z_δ/∂σ` prints `σδπ²/3` instead of `σδ²π²/3` (`dZdSigmaPrinted_ne_deriv` at `(0, 1, 2)`), and `∂Z_δ/∂δ` prints `σδπ²/3` instead of `σ²δπ²/3` (`dZdDeltaPrinted_ne_deriv` at `(0, 2, 1)`).
  2. **Score component `∂ℓ/∂σ` (line 1417)**: Prints `- (1/σ²) ∑ (xᵢ - μ)(1 - exp(-((xᵢ - μ)/σ)))` instead of `+ (1/σ²) ∑ ...` (`scoreSigmaPrinted_ne_deriv` and `scoreSigmaPrintedWithDZ_ne_deriv` at `n = 1`, `x = (1)`, `(μ, σ, δ) = (0, 1, 0)`; see also `scoreDeltaPrinted_ne_deriv` when substituting `dZdDeltaPrinted`).
  3. **Second-order partials of `Z_δ` (lines 1449, 1453, 1466, 1472)**:
     - `∂²Z_δ/∂σ²` prints `δπ²/3` instead of `δ²π²/3` (`d2ZdSigma2Printed_ne_deriv` at `(0, 1, 2)`).
     - `∂²Z_δ/∂δ²` prints `σπ²/3` instead of `σ²π²/3` (`d2ZdDelta2Printed_ne_deriv` at `(0, 2, 0)`).
     - `∂²Z_δ/∂μ∂δ` prints `4δ(μ + σγ)` omitting `- 2` (`d2ZdMuDeltaPrinted_ne_deriv` at `(0, 1, 0)`).
     - `∂²Z_δ/∂σ∂δ` prints `σπ²/3 + 4δγ(μ + σγ)` instead of `2σδπ²/3 + 4δγ(μ + σγ) - 2γ` (`d2ZdSigmaDeltaPrinted_ne_deriv` at `(0, 1, 0)`).
  4. **Hessian entry `∂²ℓ/∂σ²` (line 1492)**: Prints `+ (1/σ³) ∑ F₃(xᵢ)` instead of `- (1/σ³) ∑ F₃(xᵢ)` (`d2BgLogLikSigma2Printed_ne_deriv` at `n = 1`, `x = (1)`, `(0, 1, 0)`).
  5. **Tensor `D_{u,v}` and Fisher information matrix `I_X(Θ)` (lines 1543, 1581–1613)**:
     - Evaluating `D_{u,v}` (Eq. (5.2)) with the printed `Z_δ` partials alters five of the six distinct entries (`fisherDPrinted_01_ne`, `fisherDPrinted_02_ne`, `fisherDPrinted_11_ne`, `fisherDPrinted_12_ne`, `fisherDPrinted_22_ne`).
     - In the `(1, 1)` (0-indexed) entry of `I_X(Θ)`, the printed matrix has `- (1/σ³) E[F₃(X)]` instead of `+ (1/σ³) E[F₃(X)]`. At `(μ, σ, δ) = (0, 1, 0)`, the printed diagonal entry equals `-2 - (1 - γ)² - π²/6 < 0`, whereas the true entry equals `(1 - γ)² + π²/6 > 0` (`bgFisherMatrixPrinted_11_lt_zero`), and the remaining printed entries inherit the `D_{u,v}` discrepancies (`bgFisherMatrixPrinted_01_ne`, `bgFisherMatrixPrinted_02_ne`, `bgFisherMatrixPrinted_12_ne`, `bgFisherMatrixPrinted_22_ne`).
- **Amended theorems**: [ScoreHessian.lean](Papers/arxiv_2106_10398/ScoreHessian.lean) establishes all exact first- and second-order derivatives (`hasDerivAt_partitionZ_*`, `hasDerivAt_bgLogLik_*`, `hasDerivAt_dZd*`, `hasDerivAt_div_Z_*`, `hasDerivAt_score*_*`) and symmetric `bgHessian`; [MLEFisher.lean](Papers/arxiv_2106_10398/MLEFisher.lean) proves the zero-mean score identities (`integral_score*_eq_zero`), all six Bartlett identities (`bgFisherMatrix_eq_neg_integral_bgHessian`), the corrected closed-form Fisher matrix `bgFisherMatrix_eq`, positive semidefiniteness `bgFisherMatrix_posSemidef`, and strict positive definiteness `bgFisherMatrix_zero_one_zero_posDef` at `(0, 1, 0)`.

## Source & Attribution

- **Title**: *On the bimodal Gumbel model with application to environmental data*
- **Author(s)**: Cira E. G. Otiniano, Roberto Vila, Pedro C. Brom, Marcelo Bourguignon
- **Copyright**: Copyright © 2021 Cira E. G. Otiniano, Roberto Vila, Pedro C. Brom, Marcelo Bourguignon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.10398 (`arXiv:2106.10398v1`); arXiv stat.ME (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This formalization covers all formal mathematical definitions, propositions, lemmas, theorems, and corollaries in **Sections 2, 3 (Subsections 3.1–3.7), and 5** of `arXiv:2106.10398v1`, checked in Lean 4 (`v4.36.0`) with zero `sorry`s and **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Out of formal scope**: Section 4 (graphical PDF illustrations and R `MCMCpack` Metropolis–Hastings simulation study in Table 1 and Figures 1–3), Section 6 (empirical Corumbá atmospheric pressure data analysis, block maxima goodness-of-fit tests, Tables 2–3, and Figures 4–5), Section 7 (conclusions), and Appendix A (TPDF/TCDF simulation convergence plots) are empirical, graphical, or computational studies rather than formal mathematical claims. `%`-commented draft fragments in the source TeX (such as the commented-out method-of-moments subsection at lines 1627–1713) are also excluded.
- **Discrepancies and repairs**: Five groups of mathematical discrepancies in the compiled preprint (`arXiv:2106.10398v1`) are proved false via explicit Lean counterexamples and replaced by proved corrected statements, alongside an explicit `0 < ξ` shape restriction for the Generalized Pareto tail rate in Subsection 3.3; see `## Formalization Notes`.

## Module Layout

| Module | Source Sections | Main Mathematical Content |
|:--- |:--- |:--- |
| [Basic.lean](Papers/arxiv_2106_10398/Basic.lean) | Section 2, Subsection 3.1 | Normalization constant `partitionZ`, densities `bgPDFReal` / `bgPDF`, Borel probability measure `bgMeasure`, expectation reduction to Gumbel polynomials, incomplete log-exp moments `incompleteLogExpMoment`, truncated Gumbel moments, closed-form CDF `cdf_bgMeasure_eq`, and sign refutation for printed CDF `bgCDFPrinted`. |
| [StochasticRep.lean](Papers/arxiv_2106_10398/StochasticRep.lean) | Subsections 3.2–3.3 | Weighted Gumbel expressions `weightedGumbelCDFExpr`, `k = 2` weighted Gumbel measure `weightedGumbelSqMeasure`, refutation of `k = 1` as a CDF and of the printed `T` variable `printedStochasticT`, repaired two-component finite mixture `bgMeasure_eq_finiteMixtureMeasure` / `hasLaw_bgMeasure_of_finiteMixture`, and Klugman tail rate comparisons `klugmanRate_comparisons` (InvGamma, LogNormal, Generalized Pareto, Exponential, Gaussian, quadratic-tilted Weibull & Gamma). |
| [BimodalityHazard.lean](Papers/arxiv_2106_10398/BimodalityHazard.lean) | Subsections 3.4–3.5 | Log-derivative `bgLogDeriv`, exact derivative `bgLogDerivDerivTrue`, parameter regime `CSet`, printed vs true positivity sets `DSet` and `DSetTrue`, existence and global uniqueness of the three critical points `unique_roots_of_mem_CSet`, bimodality `bgPDFReal_bimodal` with concrete witness `bgPDFReal_one_one_two_bimodal`, survival `bgSurvival`, increasing hazard intervals `bgHazard_strictMonoOn_of_mem_CSet`, and counterexamples to Proposition 3.2 sufficiency and decreasing hazard on `DSet` / `DSetTrue`. |
| [MomentsMGF.lean](Papers/arxiv_2106_10398/MomentsMGF.lean) | Subsections 3.6–3.7 | Parametric Gamma differentiation `gammaLogMoment_eq_iteratedDeriv_Gamma`, exponential-power moments `integral_pow_mul_exp_bgMeasure`, MGF `mgf_id_bgMeasure` on the full domain `t < 1/σ` and complex MGF / characteristic function `charFun_bgMeasure`, exact values `I(1; 0, +∞)`–`I(6; 0, +∞)`, general raw moments `integral_pow_bgMeasure_eq`, explicit first three moments, variance positivity `variance_id_bgMeasure_pos`, standardized moments, and `HasLaw` bridges. |
| [ScoreHessian.lean](Papers/arxiv_2106_10398/ScoreHessian.lean) | Section 5 (lines 1363–1547) | Log-likelihood `bgLogLik` / `bgLogLik₁`, first- and second-order partial derivatives of `partitionZ`, score vector `bgScoreVec`, `D_{u,v}` tensor `fisherD`, auxiliary functions `bgF1`–`bgF4`, all nine second-order log-likelihood derivatives forming symmetric `bgHessian`, and counterexamples to printed Section 5 derivative and `D_{u,v}` formulas. |
| [MLEFisher.lean](Papers/arxiv_2106_10398/MLEFisher.lean) | Section 5 (lines 1548–1619) | Integrability of `bgF1`–`bgF4`, closed-form expectations of `bgF1`–`bgF3`, zero-mean score identities, Fisher information matrix `bgFisherMatrix`, all six Bartlett identities `bgFisherMatrix_eq_neg_integral_bgHessian`, closed form `bgFisherMatrix_eq`, positive semidefiniteness `bgFisherMatrix_posSemidef`, strict positive definiteness at `(0, 1, 0)` (`bgFisherMatrix_zero_one_zero_posDef`), and counterexamples to the printed Fisher matrix `bgFisherMatrixPrinted`. |
