# `arxiv-2107.11875` — Stochastic Differential Equations in a Scale of Hilbert Spaces 2. Global Solutions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Georgy Chargaziya and Alexei Daletskii, *"Stochastic differential equations in a scale of Hilbert spaces 2. Global solutions"* (`arXiv:2107.11875v2`, TeX source revised October 24, 2021), verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Stochastic differential equations in a scale of Hilbert spaces 2. Global solutions*
- **Author(s)**: Georgy Chargaziya, Alexei Daletskii
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2107.11875v2 (`arXiv:2107.11875v2`); arXiv math.FA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved in `namespace Papers.arxiv_2107_11875` on canonical Banach/Hilbert scale, cylindrical Hilbert–Schmidt Wiener integral, cylindrical BDG $L^p$, and Kolmogorov–Chentsov process carriers under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Conditional / repaired hypotheses**: Two steps in `arXiv:2107.11875v2` omit required zero-value hypotheses (see [Formalization Notes](#formalization-notes)):
  1. Remark 4 (and Lemma 20, which invokes it) assumes without stating a bound on `f(0)` (and `B(0)`). The formalization provides explicit counterexamples (`remark_remBound_counterexample`) and proves the repaired linear growth and Lemma 20 bounds (`remark_remBound_repair_of_zero_bound`, `remark_remBound_repair_of_uniform_zero_bound`, `picardLimitProcess_norm_le`, `picardLimitProcess_norm_le_rpow`, `picardLimitProcess_norm_le_rpow_of_lt`) under the missing zero-value hypotheses.
  2. Step 1 of Lemma 24 (and hence Theorem 26) omits a uniform zero-spin interaction bound `\sup_{x, y \in \gamma} |V_{xy}(0, 0)| < \infty` from Definition 23. The formalization exhibits a counterexample (`spin_lemma_gl_counterexample`) and proves Lemma 24, the coordinate SDE equation, and Theorem 26 with explicit uniform zero-spin bounds `h0` / `hφ0` / `hΨ0`.
- **Sharp vs. paper bounds**:
  - In Lemma 20, `picardLimitProcess_norm_le` establishes the sharp exponent-`1` factor `(1 + ‖u₀‖)` at gap `β - a`, while `picardLimitProcess_norm_le_rpow` and `picardLimitProcess_norm_le_rpow_of_lt` deduce the paper's `(1 + ‖u₀‖)^p` and `β - α` inequalities via monotonicity of `ovsyannikovSeries`.
  - In Section 8 (Proposition 29 and Example 2), `weightedIntegralOp_hasGeneralizedLipschitzConst_sharp` and `weightedMatrixOp_hasGeneralizedLipschitzConst_sharp` establish the sharp generalized Lipschitz exponent `q = 1 / δ` on weighted $L^p(\mathbb{R})$ and $\ell^p(\mathbb{Z})$ scales; `_subquadratic` (`(p - 1) / δ` for `1 < p ≤ 2`) and `_paper` (`(p - 1) / (p * δ)` for all `p > 1`) deduce the paper's stated exponent via `HasGeneralizedLipschitzConst.mono_exp`.
- **Informal background remarks**: Motivational remarks citing external point-process results (the Poisson/Gibbs-Ruelle discussion preceding the logarithmic bound in Section 7 and marked configuration space background in Section 1) are outside the deterministic claims of the paper; the deterministic implication from the logarithmic density bound to Condition 21 is proved unconditionally in `hasPolynomialDensityBound_of_log_bound`.

## Module Map

### Supporting Reusable Modules (`PaperLib/`)

| Module | Contents |
|---|---|
| [`PaperLib/Analysis/NormedSpace/BanachScale.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/BanachScale.lean) | `NormedSpace.BanachScale`, `HilbertScale`, `DecreasingBanachScale`, `HilbertSchmidtOperator`, `IsScaleCompatible`, `HasGeneralizedLipschitzConst`, `IsGeneralizedLipschitz`, linear-growth repairs, and `exists_isGeneralizedLipschitz_not_linear_growth` |
| [`PaperLib/Probability/VariationalSPDE/CylindricalSmoothIto.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/VariationalSPDE/CylindricalSmoothIto.lean) | Smoothed power-function Itô $L^p$ differential inequality (`integral_norm_rpow_le_setIntegral_of_bounded`) |
| [`PaperLib/Probability/VariationalSPDE/CylindricalBdgLp.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/VariationalSPDE/CylindricalBdgLp.lean) | Da Prato–Zabczyk $L^p$ (`p ≥ 2`) moment inequalities and Fubini swaps for cylindrical Hilbert–Schmidt Wiener integrals |

### Paper Modules (`Papers/arxiv-2107.11875/`)

| Module | Paper Coverage | Key Declarations |
|---|---|---|
| [`Series.lean`](Papers/arxiv_2107_11875/Series.lean) | Eq. (18), Lemma 14, Corollaries 15, 16, Remark 10 | `ovsyannikovTerm`, `ovsyannikovSeries`, `ovsyannikovSeries_one_zero`, `summable_ovsyannikovTerm`, `tendsto_ovsyannikovTail_zero`, `picardLipConst`, `iteratedIntegral_bound` |
| [`ProcessScale.lean`](Papers/arxiv_2107_11875/ProcessScale.lean) | Section 2: scales, Remarks 3–6, $\mathfrak{Z}_T^p$ | `ScaleUnion`, `ScaleIntersection`, `remark_remBound_counterexample`, `remark_remBound_repair_of_zero_bound`, `remark_uniform_lipschitz_gl`, `remark_decreasing_scale_reparam`, `IsInProcessSpace`, `processNorm`, `exists_tendsto_processNorm_of_cauchy` |
| [`PicardOperator.lean`](Papers/arxiv_2107_11875/PicardOperator.lean) | Section 3: Eq. (8) | `process_rpow_integrable_Icc`, `IsInProcessSpace.comp_generalizedLipschitz`, `driftIntegral`, `picardWienerIntegral`, `picardMap`, `picardMap_mem_processSpace` |
| [`PicardEstimates.lean`](Papers/arxiv_2107_11875/PicardEstimates.lean) | Section 3: Eqs. (10), (11) (Theorem 8) | `picardMap_integral_sub_norm_rpow_le`, `picardMap_norm_sub_le`, `picardMap_embed_ae`, `embedProcess_picardMap_ae` |
| [`ProcessBanachScale.lean`](Papers/arxiv_2107_11875/ProcessBanachScale.lean) | Section 2.3 & Section 3 (Theorem 8) | `ProcessSpace`, `ProcessBanachSpace`, `processBanachScale`, `picardBanachMap`, `picardBanachMap_hasGeneralizedLipschitzConst`, `picardBanachMap_isGeneralizedLipschitz` |
| [`PicardIteration.lean`](Papers/arxiv_2107_11875/PicardIteration.lean) | Section 3: Corollary 9, Lemma 11, Corollary 12, Lemma 13 | `picardPartition`, `picardChainIter`, `picardIter`, `picardIter_mem_processSpace`, `picardIter_norm_sub_rpow_le`, `picardIter_norm_sub_succ_le`, `picardIter_norm_sub_le_sum_Icc` |
| [`PicardLimit.lean`](Papers/arxiv_2107_11875/PicardLimit.lean) | Section 4: Theorem 17 | `picardLimitProcess`, `tendsto_picardIter_picardLimitProcess`, `picardLimitScaleIntersection`, `picardMap_picardLimitProcess_ae`, `picardLimitProcess_unique`, `picardLimitScaleIntersection_unique` |
| [`GlobalExistence.lean`](Papers/arxiv_2107_11875/GlobalExistence.lean) | Section 5 (Theorem 18), Section 2 (Theorem 7), Section 6 (Lemma 20) | `picardLimitProcess_integral_norm_sub_rpow_le`, `exists_continuous_modification_picardLimitProcess`, `global_existence_uniqueness`, `picardLimitProcess_norm_le`, `picardLimitProcess_norm_le_rpow`, `picardLimitProcess_norm_le_rpow_of_lt` |
| [`SpinSpaces.lean`](Papers/arxiv_2107_11875/SpinSpaces.lean) | Section 7: Condition 21, log remark, $S_\alpha^\gamma$, $\mathcal{H} = S_0^\gamma$ | `LocallyFiniteConfiguration`, `neighborCount`, `HasPolynomialDensityBound`, `hasPolynomialDensityBound_of_log_bound`, `summable_neighborCount_sq_mul_exp`, `SpinSpace`, `SpinNoiseSpace`, `spinCoordCLM`, `spinHilbertScale` |
| [`SpinInteractions.lean`](Papers/arxiv_2107_11875/SpinInteractions.lean) | Section 7: Definition 23, Condition 25, Lemma 24 | `IsAdmissibleInteraction`, `spinDriftOp`, `spinDriftOp_hasGeneralizedLipschitzConst`, `spin_lemma_gl_counterexample`, `spinDiagMulCLM`, `spinDiffusionOp`, `spinDiffusionOp_hasGeneralizedLipschitzConst`, `IsAdmissibleSpinSystem` |
| [`SpinDynamics.lean`](Papers/arxiv_2107_11875/SpinDynamics.lean) | Section 7.1: Eqs. (19)–(20), Theorem 26 | `spin_coordinate_sde_integral_equation`, `spin_global_existence_uniqueness`, `spin_coordinate_continuous` |
| [`IntegralExamples.lean`](Papers/arxiv_2107_11875/IntegralExamples.lean) | Section 8: Example 1 (Condition 27, Remark 28, Proposition 29, Remark 30) & Example 2 | `weightedLpScale`, `IsExpPolyIntegralKernelBound`, `weightedIntegralOp_hasGeneralizedLipschitzConst_sharp`, `weightedIntegralOp_hasGeneralizedLipschitzConst_paper`, `weightedIntegralOp_exponent_bounds`, `weightedIntegralOp_unbounded_diagonal`, `weightedSeqLpScale`, `IsExpPolyMatrixBound`, `weightedMatrixOp_hasGeneralizedLipschitzConst_sharp`, `weightedMatrixOp_hasGeneralizedLipschitzConst_paper`, `weightedMatrixOp_diagonal_unbounded` |

## Formalization Notes

This file records statements and proof steps in Georgy Chargaziya and Alexei Daletskii, *"Stochastic differential equations in a scale of Hilbert spaces 2. Global solutions"* (`arXiv:2107.11875v2`, TeX source revised October 24, 2021) containing statement discrepancies under the paper's standing hypotheses, together with compiling Lean 4 counterexamples and sharp repairs.

---

### 1. Linear growth bound without zero-value control (Section 2, Remark 4)

- **Compiled location**: `arXiv:2107.11875v2`, Section 2, Remark 4, Eq. (5).
- **Source claim**: Setting $v = 0$ in the generalized Lipschitz bound Eq. (4),
  $$\|f(u) - f(v)\|_{B_\beta} \le \frac{L}{|\beta - \alpha|^{1/q}} \|u - v\|_{B_\alpha},$$
  yields the linear growth estimate
  $$\|f(u)\|_{B_\beta} \le \frac{K}{|\beta - \alpha|^{1/q}} (1 + \|u\|_{B_\alpha})$$
  for some constant $K$ and all $\alpha < \beta$, without any assumption on $f(0)$. (The same deduction is invoked in Section 6, Lemma 20.)
- **Mathematical discrepancy**: Setting $v = 0$ in Eq. (4) yields
  $$\|f(u)\|_{B_\beta} \le \|f(0)\|_{B_\beta} + \frac{L}{|\beta - \alpha|^{1/q}} \|u\|_{B_\alpha}.$$
  Since $f(0)$ can depend on $\beta$ as $\beta \downarrow a$ (even for a constant scale-compatible map in $\mathcal{GL}_q(\mathfrak{B})$), $\|f(0)\|_{B_\beta}$ need not be bounded by $M |\beta - \alpha|^{-1/q}$.
- **Counterexample**: [`Papers.arxiv_2107_11875.remark_remBound_counterexample`](Papers/arxiv_2107_11875/ProcessScale.lean) (proved via [`NormedSpace.exists_isGeneralizedLipschitz_not_linear_growth`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/BanachScale.lean)) constructs the exponentially weighted Hilbert scale $B_\alpha = \{q \in \mathbb{R}^\mathbb{N} : \sum_{n=0}^\infty |q_n|^2 e^{-2\alpha n} < \infty\}$ on $[0, 1]$ (equivalently, the unweighted $\ell^2(\mathbb{N})$ model with embeddings $q_n \mapsto e^{-(\beta-\alpha)n} q_n$) and the constant scale-compatible map given by the constant sequence $(1)_{n \ge 0}$ in weighted $B_\beta = \ell^2(\mathbb{N}, e^{-2\beta n})$ (corresponding to $f_{\alpha,\beta}(u) = (e^{-\beta n})_{n \ge 0}$ in the unweighted $\ell^2(\mathbb{N})$ model). Then $f \in \mathcal{GL}_3(\mathfrak{B})$ with Lipschitz constant $1$, while $\|f_{\alpha,\beta}(0)\|_{B_\beta} = (1 - e^{-2\beta})^{-1/2} \ge (2\beta)^{-1/2}$ violates $(K / (\beta - 0)^{1/3})(1 + \|0\|_{B_\alpha})$ for every $K \in \mathbb{R}$ as $\beta \to 0^+$.
- **Sharp repair**: Assuming either a singular zero-value bound $\exists M \ge 0,\ \forall \alpha < \beta,\ \|f_{\alpha,\beta}(0)\|_{B_\beta} \le M / (\beta - \alpha)^{1/q}$ or a uniform zero-value bound $\exists C \ge 0,\ \forall \alpha < \beta,\ \|f_{\alpha,\beta}(0)\|_{B_\beta} \le C$, the linear growth estimate holds with $K = \max(L, M)$ or $K = \max(L, C(b-a)^{1/q})$ respectively:
  - [`Papers.arxiv_2107_11875.remark_remBound_repair_of_zero_bound`](Papers/arxiv_2107_11875/ProcessScale.lean)
  - [`Papers.arxiv_2107_11875.remark_remBound_repair_of_uniform_zero_bound`](Papers/arxiv_2107_11875/ProcessScale.lean)
  - In Section 6 (Lemma 20), the explicit zero-value bounds `hf0` and `hB0` on `f hαβ 0` and `B hαβ 0` are added to `picardLimitProcess_norm_le`, `picardLimitProcess_norm_le_rpow`, and `picardLimitProcess_norm_le_rpow_of_lt` in [`GlobalExistence.lean`](Papers/arxiv_2107_11875/GlobalExistence.lean).

---

### 2. Step 1 of Lemma 24 without a zero-spin interaction bound (Section 7.2)

- **Compiled location**: `arXiv:2107.11875v2`, Section 7.1 (Definition 23, Lemma 24) and Section 7.2 (Step 1).
- **Source claim**: Assuming only finite interaction range ($V_{xy} \equiv 0$ for $|x - y| \ge r$) and uniform Lipschitz continuity (Condition 25 / Lipschitz Eq. (22)) from Definition 23, Step 1 of the proof of Lemma 24 claims that $\overline{V} : S_\alpha^\gamma \to S_\beta^\gamma$ via the estimate
  $$\left|\sum_{y \in \gamma} V_{xy}(q_x, q_y)\right|^2 \le 3 C^2 \sum_{y \in \gamma_{x,r}} n_x \bigl(1 + |q_x|^2 + |q_y|^2\bigr).$$
- **Mathematical discrepancy**: Uniform Lipschitz continuity bounds only the increment $|V_{xy}(q_x, q_y) - V_{xy}(0, 0)| \le C(|q_x| + |q_y|)$, leaving the constant term $|V_{xy}(0, 0)|$ unbounded across $x, y \in \gamma$. Without a uniform bound on $|V_{xy}(0, 0)|$, even the zero configuration $\bar{q} = 0 \in S_\alpha^\gamma$ can fail to map into $S_\beta^\gamma$, so $\overline{V} \in \mathcal{GL}_q(\mathfrak{X})$ and $\widehat{V} \in \mathcal{GL}_q(\mathfrak{X}, \mathfrak{H})$ fail.
- **Counterexample**: [`Papers.arxiv_2107_11875.spin_lemma_gl_counterexample`](Papers/arxiv_2107_11875/SpinInteractions.lean) shows that for every $b \ge 0$ and $\alpha \in \mathbb{R}$, on the regular lattice $\gamma = \{(k) : k \in \mathbb{N}\} \subset \mathbb{R}^1$ (satisfying `LocallyFiniteConfiguration γ` and `HasPolynomialDensityBound γ 1 3 3`), the interaction $V_{xy}(q_1, q_2) = \mathbf{1}_{x=y} e^{b \|x\|}$ satisfies `IsAdmissibleInteraction γ 1 1 V` (Definition 23), yet $\sum_{x \in \gamma} |\overline{V}_x(0)|^2 e^{-b \|x\|} = \sum_{k=0}^\infty e^{b k} = \infty$, so $\overline{V}(0) \notin S_b^\gamma$.
- **Sharp repair**: Add the explicit uniform zero-spin interaction bound $\exists C_0 \ge 0,\ \forall x, y \in \gamma,\ |V_{xy}(0, 0)| \le C_0$ alongside Definition 23 (`h0` in `spinDriftOp`, `spinDriftOp_hasGeneralizedLipschitzConst`, `spinDiffusionOp`, and `spinDiffusionOp_hasGeneralizedLipschitzConst` in [`SpinInteractions.lean`](Papers/arxiv_2107_11875/SpinInteractions.lean), and `hφ0`, `hΨ0` in `spin_coordinate_sde_integral_equation` and `spin_global_existence_uniqueness` for Theorem 26 in [`SpinDynamics.lean`](Papers/arxiv_2107_11875/SpinDynamics.lean)). Note that Step 2 of Lemma 24 (the difference bound $\|\overline{V}(\bar{q}') - \overline{V}(\bar{q}'')\|_\beta \le L (\beta - \alpha)^{-1/q} \|\bar{q}' - \bar{q}''\|_\alpha$) holds without any zero-spin assumption.
