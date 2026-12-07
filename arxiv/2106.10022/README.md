# Formalization of `arXiv:2106.10022v2` (`LocalAdaSEG`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Luofeng Liao, Li Shen, Jia Duan, Mladen Kolar, and Dacheng Tao,
*"Local AdaGrad-Type Algorithm for Stochastic Convex-Concave Optimization"* (`arXiv:2106.10022v2`),
verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Local AdaGrad-Type Algorithm for Stochastic Convex-Concave Optimization*
- **Author(s)**: Luofeng Liao, Li Shen, Jia Duan, Mladen Kolar, Dacheng Tao
- **Copyright**: Copyright © 2021 Luofeng Liao, Li Shen, Jia Duan, Mladen Kolar, Dacheng Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.10022 (`arXiv:2106.10022v2`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all formal definitions, assumptions, algorithm specifications, intermediate lemmas, main convergence theorems, and theoretical remarks in `sn-article.tex` (`arXiv:2106.10022v2`), including:
  - Problem setup, duality gap, minimax duality, and Assumptions 1–4 (bounded domain, bounded stochastic gradients, bounded variance, smoothness);
  - Algorithm 1 (`LocalAdaSEG`), feasibility invariance, worker permutation equivariance, and measurability;
  - Helper Lemmas 3, 4, 6, 7, and 8;
  - Theorems 1 and 2 (nonsmooth and smooth convergence) with explicit constants and doubling-step variance analysis;
  - Remarks 1–5 (slow cumulative gradient growth, unbounded oracles, minibatch EG baseline, single-worker baseline, and communication-interval matching) plus Appendix B.1 and Appendix C.2 (Theorem 5 and Remark 6);
  - Section 4.1 (Eq. (8)) stochastic bilinear minimax game and KKT residual characterization;
  - Joint intended-domain non-vacuity witnesses (`witness_bounded_joint_theorems`, `witness_unbounded_joint_remarks`) on `EuclideanSpace ℝ (Fin 2)` over `Measure.infinitePi`.
- **Empirical experiments**: The empirical training benchmarks and plots in Sections 4.2–4.3 and Appendix D (PyTorch runs for stochastic bilinear games, WGAN on MNIST, and BigGAN on CIFAR-10) are non-theorem experimental evaluations and are outside the formal scope.
- **Statement discrepancies**: Ten literal statement or proof-step discrepancies found in `arXiv:2106.10022v2` (along with concrete counterexamples satisfying all standing assumptions and exact Lean repairs) are documented in [Formalization Notes](#formalization-notes).

## Module Map

- `Papers/arxiv_2106_10022.lean` (module `Papers.arxiv_2106_10022`): root export module re-exporting all 14 paper modules.
- [SequenceBounds.lean](Papers/arxiv_2106_10022/SequenceBounds.lean): periodic communication set `commTimes`, guess-mismatch ratio `guessRatio`, AdaGrad logarithmic bound (Lemma 6), repaired square-root bound + `2 a / a₀` counterexample (Lemma 7), and stopping time `stopTime`.
- [SaddleProblem.lean](Papers/arxiv_2106_10022/SaddleProblem.lean): `ConvexConcaveProblem`, product domain `domZ` and Hilbert projection `projZ` API, `dualGap`, regret reduction (Lemma 8), and extragradient one-step inequalities.
- [Algorithm.lean](Papers/arxiv_2106_10022/Algorithm.lean): `ConvexConcaveProblem.IsSmooth`, `StochasticGradientOracle`, primitive-recursive multi-worker `LocalAdaSEG`, feasibility invariance, measurability, and worker symmetry.
- [BilinearGame.lean](Papers/arxiv_2106_10022/BilinearGame.lean): Sion minimax duality, i.i.d. standard Gaussian maxima concentration (Appendix B.1), and the Section 4.1 box-constrained stochastic bilinear game with `bilinearKKTResidual`.
- [StepBounds.lean](Papers/arxiv_2106_10022/StepBounds.lean): pathwise step bounds (Lemmas 3–4, Steps 1 and 3–5, Smooth Steps b–c, Theorem 5 head/tail decomposition) and counterexamples to Lemma 3's un-doubled bound, Eq. (C19), and Eq. (C29).
- [StochasticAnalysis.lean](Papers/arxiv_2106_10022/StochasticAnalysis.lean): coordinate-product independence and martingale-difference bounds, Step 2 (`𝔼[sup_z I(z)]`), worker symmetry `cumGradNorm_eq`, and Step a (`𝔼[𝒜]`).
- [StochasticRepairedNoise.lean](Papers/arxiv_2106_10022/StochasticRepairedNoise.lean): `4 σ²` second-moment bound and integrability for `repairedSmoothNoiseTerm`, event-restricted martingale bounds for Remark 2, and `dualGap` / `cumGradNorm` integrability.
- [DoublingNoiseBounds.lean](Papers/arxiv_2106_10022/DoublingNoiseBounds.lean): `s₁`/`s₂` doubling decomposition eliminating polynomial `γ` dependence on `σ` in Theorems 2 and 5.
- [UnboundedOracle.lean](Papers/arxiv_2106_10022/UnboundedOracle.lean): half-normal maxima tail bound, `unboundedGoodEvent` (`ℙ(ℰ) ≥ 1 - δ`), minibatch variance reduction `σ² / B`, and Remarks 3–5 baseline comparisons.
- [Errata.lean](Papers/arxiv_2106_10022/Errata.lean): concrete counterexamples on genuine carriers for Step 3 (`4 D²` vs `D²`), inverted smooth stopping time (`1/η ≤ 1/(2L)`), Step 2 radius (`‖z‖ ≤ D`), Section 4.1 non-symmetric `A` KKT residual, and Eq. (C40) `η²` exponent.
- [Convergence.lean](Papers/arxiv_2106_10022/Convergence.lean): Theorem 1 (`theorem_nonsmooth`, `theorem_nonsmooth_rate`), Theorem 2 (`theorem_smooth`), and Remark 1 (`remark_slow_gradient_growth`, `theorem_smooth_slow_gradient_growth`).
- [UnboundedConvergence.lean](Papers/arxiv_2106_10022/UnboundedConvergence.lean): Remark 2 unbounded Gaussian oracle bounds (`add_unboundedGradThreshold_le_two_mul`, `remark_unbounded_nonsmooth_setIntegral`, `remark_unbounded_nonsmooth_cond`, `remark_unbounded_smooth_setIntegral`, `remark_unbounded_smooth_cond`).
- [SmoothNoVConvergence.lean](Papers/arxiv_2106_10022/SmoothNoVConvergence.lean): Theorem 5 cumulative-norm-free smooth bounds (`theorem_smooth_noV`, `theorem_smooth_noV_of_diam`, `theorem_smooth_noV_paper_rates`).
- [Witness.lean](Papers/arxiv_2106_10022/Witness.lean): non-degenerate 2D skew-symmetric bilinear game and Rademacher/Gaussian oracle witnesses (`witness_bounded_joint_theorems`, `witness_unbounded_joint_remarks`).
- [Formalization Notes](#formalization-notes): detailed log of source statement discrepancies, counterexamples, and repairs.

## Formalization Notes

This section records ten mathematical discrepancies identified in the compiled LaTeX source
`sn-article.tex` (`arXiv:2106.10022v2`), *"Local AdaGrad-Type
Algorithm for Stochastic Convex-Concave Optimization"* by Luofeng Liao, Li Shen, Jia Duan,
Mladen Kolar, and Dacheng Tao, together with concrete Lean 4 counterexamples satisfying all standing
assumptions of the paper and the repaired statements formalized in this directory.

1. **Lemma 3 (`sn-article.tex:1053-1059`) — factor of `2` in `‖z̃_t^m - z_t^m‖ / η_t^m`:**
   - *Source statement*: Lemma 3 claims both `‖z̃_{t-1}^{m,*} - z_t^m‖ / η_t^m ≤ G` and `‖z̃_t^m - z_t^m‖ / η_t^m ≤ G`. While the projection bound gives `‖z_t^m - z̃_{t-1}^{m,*}‖ ≤ η_t^m ‖M_t^m‖ ≤ η_t^m G` and `‖z̃_t^m - z̃_{t-1}^{m,*}‖ ≤ η_t^m ‖g_t^m‖ ≤ η_t^m G`, by the triangle inequality the distance between `z̃_t^m` and `z_t^m` can reach `2 η_t^m G`. (Downstream in `sn-article.tex:1165-1166`, the paper already uses `‖z_t^m - z̃_t^m‖^2 ≤ 2 ‖z_t^m - z̃_{t-1}^{m,*}‖^2 + 2 ‖z̃_{t-1}^{m,*} - z̃_t^m‖^2 ≤ 4 G^2 (η_t^m)^2`, giving `(Z_t^m)^2 ≤ G^2`.)
   - *Counterexample*: `exists_norm_endIter_sub_midIter_div_stepSize_eq_two` and `not_norm_endIter_sub_midIter_div_stepSize_le` (`StepBounds.lean`) construct a bounded unbiased oracle on `[-1, 1] × [-1, 1]` with `G = 1` where `‖z̃_0^0 - z_0^0‖ / η_0^0 = 2`.
   - *Formalized repair*: `norm_endIter_sub_midIter_le_two_mul` (`StepBounds.lean`) proves `‖z̃_t^m - z_t^m‖ ≤ 2 η_t^m G`, and `gradProxySq_le_sq` proves `(Z_t^m)^2 ≤ G^2`.

2. **Lemma 7 (`sn-article.tex:1572-1581`, line 1575) — leading term `2a / a₀` vs `2a / √a₀`:**
   - *Source statement*: Displays `∑_{i=1}^n a_i / √(a₀ + ∑_{j=1}^{i-1} a_j) ≤ 2a / a₀ + 3√a + 3√(a₀ + ∑_{i=1}^{n-1} a_i)`. When `a_i = a` and `a₀` is large relative to `1` (or on `n = 1` with `a₀ = 100`, `a = 10000`), `2a / a₀` lacks the square root on `a₀`.
   - *Counterexample*: `not_sum_div_sqrt_add_lagged_partialSum_le_of_div_a0` (`SequenceBounds.lean`) evaluates `n = 1`, `a₀ = 100`, `a = 10000`, `f(0) = 10000`, yielding LHS `= 1000 > 530 = 2a / a₀ + 3√a + 3√a₀`.
   - *Formalized repair*: `sum_div_sqrt_add_lagged_partialSum_le` (`SequenceBounds.lean`) proves the bound with leading term `2a / √a₀` (giving `2 G^2 / G₀ + 3 G ≤ 5 γ G` in Step a, matching `sn-article.tex:1373`).

3. **Assumption 1 (`sn-article.tex:513-516`) vs. Steps 2–3 (`sn-article.tex:1186, 1208-1216`) and Theorem 5 threshold (`sn-article.tex:1461, 1535`):**
   - *Source statement*: Assumption 1 specifies `sup_{z ∈ 𝒵} (1/2) ‖z‖^2 ≤ D^2`, which implies `‖z‖ ≤ √2 D` and `(1/2) ‖z - w‖^2 ≤ 4 D^2` for `z, w ∈ 𝒵`. However, Step 2 (`line 1186`) uses `‖z̃_0 - z‖ ≤ D`, Step 3 (`lines 1208-1215`) uses `(1/2) ‖z̃_t^m - z‖^2 ≤ D^2` to bound `II(z) ≤ ∑_m (D^2 / η_1^m + D^2 / η_T^m)`, and Theorem 5 (`lines 1461, 1535`) assumes `T ≥ M^{1/(2ε)}` (`α ≥ 1`) so that `1/α^2 + 5/4 - 5/2 ≤ 0` cancels `𝒜_tail`, whereas `4 D^2 / η_T^m` in Step 3 yields `4 𝒜_tail` and requires `4/α^2 + 5/4 - 5/2 ≤ 0` (`α ≥ 2`, `T ≥ (4M)^{1/(2ε)}`).
   - *Counterexamples*: `not_sup_norm_sub_zero_le_domRadius` (`Errata.lean`) exhibits `z = (1, 1) ∈ [-1, 1] × [-1, 1]` (`D = 1`) with `‖z - 0‖ = √2 > 1`; `not_termII_le_paper_step3` (`Errata.lean`) exhibits a bounded smooth instance on `[-1, 1] × [-1, 1]` (`D = 1`, `T = 3`, `z = (1, 1)`) where `termII > 6.6` while `∑_m (D^2 / η_0^m + D^2 / η_3^m) < 5`.
   - *Formalized repair*: `norm_le_sqrt_two_mul_domRadius` and `half_norm_sub_sq_le` (`SaddleProblem.lean`), `integral_sSup_termI_le` (`StochasticAnalysis.lean`, `√2 D`), `termII_le` (`StepBounds.lean`, `4 D^2 / η_T`), and `theorem_smooth_noV` (`SmoothNoVConvergence.lean`, threshold `(4 M)^{1/(2ε)} ≤ T`), alongside `termII_le_of_diam` and `theorem_smooth_noV_of_diam` recovering the original constants when `(1/2) ‖z - w‖^2 ≤ D^2` is explicitly assumed on `domZ`.

4. **Smooth stopping time (Appendix C.2, Eq. (C11), `sn-article.tex:1286` and Step c, `lines 1404-1410`):**
   - *Source statement*: Eq. (C11) (line 1286) defines `τ_m^* := max { t ∈ [T] : 1 / η_t^m ≤ 1 / (2 L) }`, whereas Step c (`line 1410`) uses `η_t^m ≤ 1 / (2 L)` for `t ≥ τ_m^* + 1`, which requires the opposite inequality `η_t^m ≥ 1 / (2 L)` (equivalently `1 / η_t^m ≤ 2 L`) on the head `t ≤ τ_m^*`.
   - *Counterexample*: `not_termCTail_sub_termBTail_nonpos_of_inverted_stopTime` (`Errata.lean`) exhibits a `10`-smooth, `10`-bounded instance (`G₀ = α = D = 1`) where `invertedStopTime = 0` and `𝒞_tail - ℬ_tail > 0`.
   - *Formalized repair*: `stopTime` (`SequenceBounds.lean`) uses `1 / (2 L) ≤ η_t`, establishing `termCTail_sub_termBTail_nonpos`, `termATail_add_termCTail_sub_termBTail_nonpos`, and `four_mul_termATail_add_termCTail_sub_termBTail_nonpos` (`StepBounds.lean`).

5. **Sign inside smooth noise vector `ζ_t^m` (Eq. (C17) and Eq. (C19), `sn-article.tex:1327, 1334`):**
   - *Source statement*: Eq. (C17) (line 1327) defines `ζ_t^m := (g_t^m - G(z_t^m)) + (M_t^m - G(z̃_{t-1}^{m,*}))` with `+` between the two stochastic noise terms, so `‖g_t^m - M_t^m‖ ≤ ‖ζ_t^m‖ + ‖G(z_t^m) - G(z̃_{t-1}^{m,*})‖` (`line 1334`, used in Eq. (C19)) does not hold when subtracting `G(z_t^m) - G(z̃_{t-1}^{m,*})`.
   - *Counterexample*: `not_termIV_le_smoothNoiseTerm` (`StepBounds.lean`) constructs an `L = 0` instance with opposite stage noise where `termIV = 4` while `smoothNoiseTerm = 0` and `termCHead = termCTail = 0`.
   - *Formalized repair*: `smoothDualNoiseDiff` and `repairedSmoothNoiseTerm` (`StepBounds.lean`) use `(g_t^m - G(z_t^m)) - (M_t^m - G(z̃_{t-1}^{m,*}))`, proving `termIV_smooth_le` (`StepBounds.lean`) and `integral_norm_sq_smoothDualNoiseDiff_le` (`≤ 4 σ^2`, `StochasticRepairedNoise.lean`).

6. **Eq. (C29) (`sn-article.tex:1399`) — inverted logarithm argument and missing `max(1, ·)`:**
   - *Source statement*: Step b (`line 1399`) writes `6 γ^2 + 4 log(α D / (2 G_0 L))`, whereas Lemma 6 on `(Z_t^m)^2` up to `τ_m^*` yields `2 log(1 + ∑_{τ < τ_m^* - 1} (Z_τ^m)^2 / G_0^2) ≤ 2 log((α D / (G_0 η_{τ_m^* - 1}^m))^2) ≤ 4 log max(1, 2 α D L / G_0)`. Without `max(1, ·)` and with `α D / (2 G_0 L)` inverted, the RHS can even be negative while `𝒞_head ≥ 0`.
   - *Counterexample*: `not_termCHead_le_paper_formula` (`StepBounds.lean`) sets `D = 1`, `α = 1`, `L = 10`, `G_0 = G = 20`, giving `termCHead ≥ 0` while `6 γ^2 + 4 log(1 / 400) < 0`.
   - *Formalized repair*: `termCHead_le` (`StepBounds.lean`) proves the bound with `6 γ^2 + 4 log(max 1 (2 α D L / G_0))`.

7. **Eq. (C40) (`sn-article.tex:1484-1520`) — `(η_t^m)^2` vs `η_t^m`:**
   - *Source statement*: Lines 1484, 1487, 1489, and 1512 write `(1/α^2) (η_t^m)^2 (Z_t^m)^2` in `𝒜`, `𝒜_head`, and `𝒜_tail`, whereas `(D/α) (Z_t^m)^2 / √(G_0^2 + ∑ Z^2) = (1/α^2) η_t^m (Z_t^m)^2` has first power `η_t^m` (matching Eq. (C13) at line 1305 and Step c at line 1532).
   - *Counterexample*: `not_termAHead_sq_stepSize_le` (`Errata.lean`, `D = 100`, `L = 1/1000`, `G_0 = G = α = 1`) witnesses inequality of the defining rewrite and shows `(1/α^2) η^2 Z^2 > 5 γ G D M / α + 6 L D^2 M`.
   - *Formalized repair*: `termA`, `termAHead`, and `termATail` (`StepBounds.lean`) use first-power `stepSize` (`η_t^m`), proving `termII_le_termA` and `termAHead_le`.

8. **Step d and variance `σ` dependence in Theorems 2 and 5 (`sn-article.tex:661-668, 1282, 1360, 1412-1434, 1463, 1538`):**
   - *Proof note*: Applying Lemma 6 directly in Step d (`lines 1428-1431`, Eq. (C37)) gives `√(6 γ^2 + 2 log(1 + γ^2 T))` multiplying `σ D √(M T)`, which introduces a linear `γ` factor (as written in lines 1282, 1360, 1434, 1444, 1447, 1538 as `O(γ σ D √(MT))`) rather than the `γ`-polynomial-free `σ D / √(M T)` rate stated in Theorem 2 (Eq. (7)) and Theorem 5.
   - *Formalized resolution*: `DoublingNoiseBounds.lean` (`repairedSmoothNoiseTerm_le_det`, `repairedSmoothNoiseTerm_le_var`, `setIntegral_repairedSmoothNoiseTerm_le_det`, `integral_repairedSmoothNoiseTerm_le_var`) partitions steps into small-step (`s₁`) and doubling-step (`s₂`) indices, replacing `6 γ^2` inside the square root by `1 + 3 log γ` and proving the stated `γ`-polynomial-free `σ` variance dependence in `theorem_smooth` (`Convergence.lean`) and `theorem_smooth_noV` (`SmoothNoVConvergence.lean`).

9. **Section 4.1 KKT residual (Eq. (8), `sn-article.tex:891-898`):**
   - *Source statement*: Line 894 writes `‖y - Π_{C^n}(y + (Ax + c))‖^2` in `Res(x, y)^2` and states `Res(x^*, y^*) = 0 ↔ (x^*, y^*)` is a saddle point of `xᵀ A y + bᵀ x + cᵀ y`. For general non-symmetric `A`, differentiating in `y` gives `Aᵀ x + c` rather than `A x + c` (Section 4.1's synthetic experiment generates symmetric `A` on line 900, for which both agree).
   - *Counterexample*: `exists_bilinearSymmKKTResidual_eq_zero_not_isSaddlePointOn` (`Errata.lean`) shows for skew-symmetric `A = [[0, 1], [-1, 0]]`, `b = c = 0`, `x = (1, 1)`, `y = (1, -1)` that `bilinearSymmKKTResidual A 0 0 x y = 0` while `(x, y)` is not a saddle point.
   - *Formalized repair*: `bilinearKKTResidual` (`BilinearGame.lean`) uses `A.transpose`, establishing `bilinearKKTResidual_eq_zero_iff_isSaddlePointOn` for arbitrary matrices `A`, while `bilinearSymmKKTResidual_eq_zero_iff_isSaddlePointOn` establishes the equivalence for symmetric `A`.

10. **Remark 4 (`sn-article.tex:741`) — noise-dominant regime `σ = Ω(‖G‖_∞ √M)` vs `σ = Ω(‖G‖_∞ √K)`:**
    - *Source statement*: Remark 4 compares minibatch EG (`O(σ D / √(KMR) + ‖G‖_∞ D / √R)`) against single-worker EG (`O((σ + ‖G‖_∞) D / √T)` with `T = K R`) in the nonsmooth setting and states that minibatch EG improves on the single-worker baseline in the noise-dominant regime `σ = Ω(‖G‖_∞ √M)`. Because `1 / √R = √K / √T`, dominating the minibatch deterministic term `‖G‖_∞ D √K / √T` by the single-worker variance term `σ D / √T` requires `σ = Ω(‖G‖_∞ √K)` rather than `σ = Ω(‖G‖_∞ √M)` (for example, at `M = 1`, `K = 10000`, `R = 1`, the deterministic ratio scales with `√K = 100` while `√M = 1`).
    - *Formalized repair*: `minibatch_nonsmooth_rate_le_two_mul_single_worker` (`UnboundedOracle.lean`) assumes `‖G‖_∞ √K ≤ σ` (corresponding to `σ = Ω(‖G‖_∞ √K)`) and proves that the minibatch nonsmooth rate is at most twice the single-worker nonsmooth rate, alongside `minibatch_var_rate_le_single_worker` for the variance term.
