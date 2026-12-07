# Lessons from the German Tank Problem (`arXiv:2101.08162v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of George Clark, Alex Gonye, and Steven J. Miller, *Lessons from the German Tank Problem* (`arXiv:2101.08162v2`, compiled source `GTPv10.tex`).

## Formalization Notes

The following three minor typographical discrepancies were identified in the compiled source `GTPv10.tex` (`arXiv:2101.08162v2`) during formalization. Each is resolved in the Lean modules and accompanied by a compiling counterexample in [`Papers/arxiv_2101_08162/Regression.lean`](Papers/arxiv_2101_08162/Regression.lean).

1. **Sign in intermediate decomposition of $T_2$ (`GTPv10.tex`, Section 3.2, line 455)**
   - *Source statement*: After rewriting $T_2$ as a difference of two positive sums $T_{21}$ and $T_{22}$, line 455 prints `= T_{21} + T_{22}` instead of `= T_{21} - T_{22}`, although line 464 immediately substitutes the correct signs $\mathbb{E}[S] = T_1 + T_{22} - T_{21} = N(k - 1) + (k - 1) - T_{21}$.
   - *Counterexample & resolution*: For $N = 3, k = 2$ (e.g. $N_1 = 1, N_2 = 3$), $T_1 = 3$ and $\mathbb{E}[S] = 4/3$, while $T_{21} = 8/3$ and $T_{22} = 1$, so $T_2 = T_1 - \mathbb{E}[S] = T_{21} - T_{22} = 5/3 \ne 11/3 = T_{21} + T_{22}$. Verified in `Papers.arxiv_2101_08162.erratum_term2_sign_discrepancy` and `unknownMinExpectedSpread_eq_term_decomp`.

2. **Theoretical slope in Figure `fig:lsfkis5` caption (`GTPv10.tex`, Appendix A.3, line 554)**
   - *Source statement*: For fixed $k = 5$, the caption of Figure `fig:lsfkis5` prints `Theory: m = .883 N + .883`, whereas $\mathbb{E}[M \mid N, 5] = \frac{5}{6}(N + 1) = \frac{5}{6}N + \frac{5}{6} \approx 0.833 N + 0.833$ (matching the empirical best-fit slope `0.828` reported in the same caption).
   - *Counterexample & resolution*: At $N = 5, k = 5$, $\mathbb{E}[M \mid 5, 5] = 5 \ne 0.883 \cdot 5 + 0.883 = 5.298$. Verified in `Papers.arxiv_2101_08162.erratum_fig_lsfkis5_caption_slope` and `knownMinExpectedMax_k_five`.

3. **Theoretical slope in Figure `fig:avekNm` caption (`GTPv10.tex`, Appendix A.3, line 563)**
   - *Source statement*: The caption of Figure `fig:avekNm` reads `Plot of N vs maximum observed tank m for fixed k=1. Theory: N = 1.5 m - 1`, whereas for $k = 1$ the theoretical estimator is $\widehat{N}(m, 1) = m(1 + 1/1) - 1 = 2m - 1$ (while $1.5 m - 1$ corresponds to $k = 2$).
   - *Counterexample & resolution*: At $m = 10, k = 1$, $\widehat{N}(10, 1) = 19 \ne 1.5 \cdot 10 - 1 = 14$. Verified in `Papers.arxiv_2101_08162.erratum_fig_avekNm_caption_slope` and `knownMinEstimate_one`.

## Source & Attribution

- **Title**: *Lessons from the German Tank Problem*
- **Author(s)**: George Clark, Alex Gonye, Steven J Miller
- **Copyright**: Copyright © 2021 George Clark, Alex Gonye, Steven J Miller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.08162 (`arXiv:2101.08162v2`); arXiv stat.OT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, combinatorial identities, probability mass functions, closed-form expectations, unbiased estimators, boundary/monotonicity checks, ordinary least squares derivations, and functional-form approximations in Sections 2–3 and Appendix A of `GTPv10.tex` (`arXiv:2101.08162v2`) are formalized and proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

Section 1 (historical motivation), Section 4 (historical WW2 table comparing espionage and statistical estimates, Figure `fig:spiesversusstats`), and the Monte Carlo simulation figures in Appendix A (`fig:bday10000sims10000to100000sim`, `fig:listplot1000Nminusmvsmk`, `fig:lsfkis1`, `fig:lsfkis5`, `fig:avekNm`, `fig:listplot10000logmk`, `fig:sniffoutk`) are historical or empirical illustrations rather than mathematical theorems; the analytical formulas behind them are formalized in `KnownMinimum.lean` and `Regression.lean`.

## Module Map

- [`Papers/arxiv_2101_08162.lean`](Papers/arxiv_2101_08162/): Root umbrella importing all submodules.
- [`Papers/arxiv_2101_08162/Combinatorics.lean`](Papers/arxiv_2101_08162/Combinatorics.lean): Pascal's identity (`pascal_identity`, `pascal_identity_combinatorial`), the inductive and generalized hockey-stick identities (`hockey_stick_identity`, `hockey_stick_identity_general`), and the finite uniform sampling spaces `knownMinSampleSpace` and `unknownMinSampleSpace` with `MeasureTheory.Measure.uniformOfFinset`.
- [`Papers/arxiv_2101_08162/KnownMinimum.lean`](Papers/arxiv_2101_08162/KnownMinimum.lean): Section 2 (``) sample maximum `sampleMax`, complete-census maximum `sampleMax_eq_of_mem_knownMinSampleSpace_self`, both counting derivations of $\Pr(M = m) = \binom{m - 1}{k - 1} / \binom{N}{k}$ (`knownMinMaxCount_eq_sub`, `knownMinMaxCount_eq_choose`, `knownMinMaxPMF_sub_div_eq_choose_div`, `knownMinMaxPMF_eq_choose_div`), Remark 380 recovery of Pascal's identity (`pascal_identity_from_sample_max`), exact expectation $\mathbb{E}[M] = \frac{k(N + 1)}{k + 1}$ (`knownMinExpectedMax_eq`, `knownMinExpectedMax_eq_sampleSpace_avg`), unbiased estimator $\widehat{N}(m, k) = m(1 + 1/k) - 1$ (`knownMinEstimate`, `knownMinEstimate_sub_eq`, `knownMinEstimate_unbiased`), lower bound `le_knownMinEstimate`, extreme cases (`k = 1`, `k = 2`, `k = 5`, `k = N`), and monotonicity.
- [`Papers/arxiv_2101_08162/UnknownMinimum.lean`](Papers/arxiv_2101_08162/UnknownMinimum.lean): Section 3 (``) sample minimum `sampleMin`, maximum `sampleMaxZ`, and spread $S = M_2 - M_1$ (`sampleSpread`), complete-census spread `sampleSpread_eq_of_mem_unknownMinSampleSpace_self`, bijective fiber decomposition by minimum (`unknownMinSpreadCount_eq_sum`, `unknownMinSpreadCount_eq_mul`), exact probability mass function $\Pr(S = s) = \frac{(N - s)\binom{s - 1}{k - 2}}{\binom{N}{k}}$ (`unknownMinSpreadPMF_eq_sum_div`, `unknownMinSpreadPMF_eq_mul_div`), termwise decomposition $T_1 - (T_{21} - T_{22})$ (`unknownMinExpectedSpread_eq_term_decomp`), exact expectation $\mathbb{E}[S] = (N + 1)\frac{k - 1}{k + 1}$ (`unknownMinExpectedSpread_eq`, `unknownMinExpectedSpread_eq_sampleSpace_avg`), unbiased estimator $\widehat{N}(s, k) = s\left(1 + \frac{2}{k - 1}\right) - 1$ (`unknownMinEstimate`, `unknownMinEstimate_unbiased`), lower bound `add_one_le_unknownMinEstimate`, and shifted-interval witness (`unknownMin_shifted_witness`).
- [`Papers/arxiv_2101_08162/Regression.lean`](Papers/arxiv_2101_08162/Regression.lean): Appendix A (``) ordinary least squares objective `olsErrorSum`, partial derivatives and normal equations (`olsErrorSum_deriv_a`, `olsErrorSum_deriv_b`, `olsGramMatrix_mulVec_eq_iff_deriv_eq_zero`, `olsErrorSum_eq_olsObjective`), multivariate basis regression (`general_linear_basis_regression`), $2 \times 2$ Gram matrix `olsGramMatrix`, determinant identities (`det_olsGramMatrix_eq`, `det_olsGramMatrix_eq_sq_card_mul_sampleVariance`, `det_olsGramMatrix_eq_half_sum_sq_sub`), invertibility criterion (`det_olsGramMatrix_pos_iff`), closed-form matrix-inverse solution (`inv_olsGramMatrix_mulVec_eq`), forward regression (`knownMinExpectedMax_linear_in_N`), group-averaged regression recovery (`group_averaged_ols_recovers_estimator`, `group_averaged_ols_witness`), log-linearization and first-order bound (`log_power_law_eq`, `log_gtp_functional_form`, `log_gtp_functional_form_exp`, `abs_log_one_add_div_sub_le`, `log_slope_sub_one_eq`), and compiling counterexamples for three minor caption/display discrepancies documented in `## Formalization Notes`.
