# PoBO: A Polynomial Bounding Method for Chance-Constrained Yield-Aware Optimization of Photonic ICs (`arXiv:2107.12593v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below cite the compiled LaTeX source of Zichang He and Zheng Zhang, *PoBO: A Polynomial Bounding Method for Chance-Constrained Yield-Aware Optimization of Photonic ICs* (`arXiv:2107.12593v2`).

---

### 1. Lower-Bound Hypothesis in Unscaled Kinship Risk-Integral Bound (Eq. (9))

- **Source location**: `proposed_method.tex`, Section 3.2, Eq. (9), lines 83–86 (`arXiv:2107.12593v2`).
- **Note**: Definition 1 (lines 25–32) defines a kinship function $\kappa : [-1, \infty) \to \mathbb{R}$ and Theorem 1 (lines 35–41) explicitly assumes $g(\mathbf{x}, \boldsymbol{\xi}) \ge -1$ to conclude $\mathbb{P}\{\boldsymbol{\xi} \in \mathbf{\Xi} : g(\mathbf{x}, \boldsymbol{\xi}) > 0\} \le V_\kappa(\mathbf{x})$. In Eq. (9) (lines 83–86), however, the inequality
  \[
    \mathbb{P}_{\boldsymbol{\xi}}(y_i(\mathbf{x}, \boldsymbol{\xi}) > u_i) \le \int_{\mathbf{\Xi}} \kappa_\rho(y_i(\mathbf{x}, \boldsymbol{\xi}) - u_i)\,\mu(\boldsymbol{\xi})\,d\boldsymbol{\xi} \le \epsilon_i
  \]
  is written directly for the unscaled residual $y_i(\mathbf{x}, \boldsymbol{\xi}) - u_i$ without the lower bound $-1 \le y_i(\mathbf{x}, \boldsymbol{\xi}) - u_i$ (which is subsequently supplied by the scaling step in Section 4.3, `implementation.tex` lines 84–100, Eq. (12)). If a polynomial kinship function takes negative values below $-1$ (for instance $\kappa_1(z) = z + 1$ for $z < -1$), the risk integral can fall below the violation probability when $y_i(\mathbf{x}, \boldsymbol{\xi}) - u_i < -1$.
- **Lean counterexample**: `Papers.arxiv_2107_12593.exists_riskIntegral_le_not_chanceConstrained_of_unbounded` in [`Kinship.lean`](Papers/arxiv_2107_12593/Kinship.lean) constructs a continuous uniform random variable on $[-10, 1]$ (`TauCeti.Probability.uniformMeasure (-10) 1`) with $y_0(x, \xi) = \xi$, $u_0 = 0$, threshold $\epsilon_0 = 1/20$, and degree-$1$ polynomial kinship $\kappa_1(z) = z + 1$, whose risk integral equals $-7/2 \le 1/20$ while the satisfaction probability is $10/11 < 19/20$ (violation probability $1/11 > 1/20$).
- **Amended formalization**: `Papers.arxiv_2107_12593.isChanceConstrainedFeasible_of_riskIntegral_le` in [`Kinship.lean`](Papers/arxiv_2107_12593/Kinship.lean) includes the hypothesis $\forall \boldsymbol{\xi},\, -1 \le y_i(\mathbf{x}, \boldsymbol{\xi}) - u_i$, and `Papers.arxiv_2107_12593.neg_one_le_scaledYieldEval_on_box` in [`SurrogateScaling.lean`](Papers/arxiv_2107_12593/SurrogateScaling.lean) together with `Papers.arxiv_2107_12593.isChanceConstrainedFeasible_of_isPoBORiskFeasible` in [`PoBOFramework.lean`](Papers/arxiv_2107_12593/PoBOFramework.lean) establish the scaled version from Section 4.3 (Eq. (12)).

---

### 2. Coefficient-Matching Indexing and Factorial Notation in the Hankel SDP (Eqs. (19)–(20))

- **Source location**: `appendix.tex`, Appendix A, Eq. (19) (lines 6–10) and Eq. (20) (lines 41–43).
- **Note**: In reformulating the polynomial nonnegativity constraint $\kappa_\rho'(z) \ge 0$ for all $z \ge -1$ (i.e., $q(u) := \kappa_\rho'(u - 1) \ge 0$ for all $u \ge 0$) via Lukács's sum-of-squares representation $q(u) = s_1(u) + u s_2(u)$ with $\deg s_1 \le 2 n_1$ and $\deg s_2 \le 2 n_2$, the displayed SDP (Eqs. (19)–(20)) contains four typographical discrepancies:
  1. **Omitted top index $m = \rho - 1$**: Line 43 writes $m = 0, 1, \ldots, \rho - 2$, leaving the degree-$(\rho - 1)$ coefficient of $\kappa_\rho'(u - 1)$ unconstrained. For $\rho = 3$, this permits $\zeta_3$ to grow arbitrarily large while $\int_{-1}^0 \kappa_3(z)\,dz \to -\infty$.
  2. **Factorial denominator $k!$ instead of $m!$**: Line 42 writes $\frac{i!(-1)^{i-m-1}}{k!(i-m-1)!}\zeta_i$ instead of $\frac{i!(-1)^{i-m-1}}{m!(i-m-1)!}\zeta_i$ (the $m$-th Taylor coefficient of $\kappa_\rho'(u - 1)$ at $u = 0$).
  3. **Anti-diagonal offset $i + j = m + 1$ at $m = 0$**: Lines 7–10 (Eq. (19)) define $\mathbf{H}_{k, m}(i, j) = 1$ when $i + j = m + 1$ uniformly for $k = 1, 2$. At $m = 0$, the condition $i + j = 1$ yields $\mathbf{H}_{1, 0} = \mathbf{H}_{2, 0} = \mathbf{0}$ under **both** 1-based matrix indices $1 \le i, j \le n_k + 1$ (since $i + j \ge 2 > 1$ for every matrix size, where $[u^m] s_1(u)$ requires $i + j = m + 2$ while $[u^m](u s_2(u))$ requires $i + j = m + 1$) and 0-based matrix indices $0 \le i, j \le n_k$ at $\rho = 2$ ($n_1 = n_2 = 0$, where $i + j = 0 \ne 1$, since $[u^m] s_1(u)$ requires $i + j = m$ and $[u^m](u s_2(u))$ requires $i + j = m - 1$), making the $m = 0$ constant-term equation infeasible whenever $\kappa_\rho'(-1) > 0$.
  4. **Unshifted second trace $\mathrm{Tr}(\mathbf{Y}_2 \mathbf{H}_{2, m})$**: Line 41 writes $\mathrm{Tr}(\mathbf{Y}_1 \mathbf{H}_{1, m}) + \mathrm{Tr}(\mathbf{Y}_2 \mathbf{H}_{2, m})$ with identical selector offset for $s_1(u)$ and $u s_2(u)$ instead of shifting the second selector to $\mathbf{H}_{2, m - 1}$ for $m \ge 1$ (and $0$ at $m = 0$).
- **Lean counterexamples**:
  - `Papers.arxiv_2107_12593.erratum_eq_sol_poly_kinship_omitted_top_constraint` (unbounded below for $\rho = 3$ when $m = \rho - 1$ is omitted),
  - `Papers.arxiv_2107_12593.erratum_eq_sol_poly_kinship_factorial_typo` (evaluates to $6 \ne 3$ at $\rho = 3, m = 2, k = 1$ on $(X + 1)^3$),
  - `Papers.arxiv_2107_12593.erratum_eq_sol_poly_kinship_hankel_indexing` (makes $m = 0$ infeasible on $\frac{1}{2}(X+1) + \frac{1}{2}(X+1)^2$ under both 0-based and 1-based matrix indexing),
  - `Papers.arxiv_2107_12593.erratum_eq_sol_poly_kinship_unshifted_H2` (makes $(X+1)^2$ infeasible at $\rho = 3$)
  in [`HankelSDP.lean`](Papers/arxiv_2107_12593/HankelSDP.lean).
- **Amended formalization**: `Papers.arxiv_2107_12593.isPolyKinship_iff_exists_posSemidef` in [`HankelSDP.lean`](Papers/arxiv_2107_12593/HankelSDP.lean) proves the exact equivalence for all $\rho \ge 1$ with $m \in \{0, \ldots, \rho - 1\}$, denominator $m!(i - m - 1)!$, 0-based Hankel selector `Optimization.SumOfSquares.hankelSelector`, and the shifted second trace term $\mathbf{1}_{m \ge 1}\,\mathrm{Tr}(\mathbf{Y}_2 \mathbf{H}_{2, m - 1})$.

## Source & Attribution

- **Title**: *PoBO: A Polynomial Bounding Method for Chance-Constrained Yield-Aware Optimization of Photonic ICs*
- **Author(s)**: Zichang He, Zheng Zhang
- **Copyright**: Copyright © 2021 Zichang He, Zheng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.12593 (`arXiv:2107.12593`, version `arXiv:2107.12593v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, propositions, theorems, Hankel SDP reformulations, cubature-exactness equivalences, soundness guarantees, conservatism proofs, and benchmark problem formulations from the compiled LaTeX source of `arXiv:2107.12593v2`, verified in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

External numerical solver execution logs and physical photonic circuit simulation tables in Section 5 (MATLAB, GloptiPoly 3 hierarchical SDP runs, and physical device simulations) are outside the scope of deductive theorem proving; instead, the exact algebraic problem formulations, scaling constants, degree bounds, cubature soundness theorems, moment-bounding infeasibility proofs, and non-degenerate feasible witnesses for all three benchmarks are formalized and proved.

## Section-to-Module Map

| Paper Section / Appendix | Compiled Source | Lean Module (`Papers.arxiv_2107_12593`) | Main Formalized Results |
|:--- |:--- |:--- |:--- |
| §2 Background & §5 Empirical Gaps | `preliminary.tex`, `numerical_result.tex` | [`ChanceConstrained.lean`](Papers/arxiv_2107_12593/ChanceConstrained.lean) | `yieldIndicator`, `yield`, `IsChanceConstrainedFeasible`, `IsMomentBoundingFeasible`, `isChanceConstrainedFeasible_of_isMomentBoundingFeasible`, `exists_chanceConstrained_not_momentBounding`, `indivIndicator`, `indivSuccessRate`, `constraintGap` |
| §3 Kinship Functions & Poly Kinship | `proposed_method.tex` | [`Kinship.lean`](Papers/arxiv_2107_12593/Kinship.lean) | `IsKinshipFunction`, `indLimitKinship`, `IsOptimalKinshipFunction`, `riskIntegral`, `measureReal_gt_zero_le_riskIntegral`, `IsPolyKinship`, `IsOptimalPolyKinship`, `exists_isOptimalPolyKinship`, `tendsto_polyKinshipObj_of_isOptimalPolyKinship`, `quarter_le_polyKinshipObj_of_convexOn_degree_three`, `exists_isPolyKinship_three_strict_lt_all_convexOn` |
| App. A Hankel SDP Reformulation | `appendix.tex` | [`HankelSDP.lean`](Papers/arxiv_2107_12593/HankelSDP.lean) | `coeff_derivative_comp_X_sub_one`, `isPolyKinship_iff_exists_posSemidef`, `erratum_eq_sol_poly_kinship_omitted_top_constraint`, `erratum_eq_sol_poly_kinship_factorial_typo`, `erratum_eq_sol_poly_kinship_hankel_indexing`, `erratum_eq_sol_poly_kinship_unshifted_H2` |
| §4.1 & §5 / App. B Uncertainty Models | `implementation.tex`, `numerical_result.tex`, `appendix.tex` | [`UncertaintyModel.lean`](Papers/arxiv_2107_12593/UncertaintyModel.lean) | `euclideanBox`, `uniformBox`, `truncMultiNormal`, `truncNormalMixture`, `synUncertaintyMeasure`, `mziUncertaintyMeasure`, `ringUncertaintyMeasure` (`Matrix.PosDef` & `IsProbabilityMeasure`) |
| §4.1–4.3 Surrogates, gPC & Scaling | `implementation.tex` | [`SurrogateScaling.lean`](Papers/arxiv_2107_12593/SurrogateScaling.lean) | `surrogateEval`, `gpcExpansion`, `totalDegree_gpcExpansion_le`, `chanceConstrainedObj_gpcExpansion_of_meanZero`, `yieldMetricMin`, `scaledYieldMetric`, `scaledYieldEval`, `neg_one_le_scaledYieldEval_on_box`, `kinshipComposite`, `riskIntegrandPoly` |
| §4.4 Cubature & PoBO Reformulation | `implementation.tex` | [`PoBOFramework.lean`](Papers/arxiv_2107_12593/PoBOFramework.lean) | `IsPolyExactCubature`, `cubatureResidualSq`, `isPolyExactCubature_iff_cubatureResidualSq_eq_zero`, `exists_pos_isPolyExactCubature_of_ae_mem_compact`, `IsPoBORiskFeasible`, `IsPoBOCubatureFeasible`, `IsPoBORiskOptimal`, `IsPoBOCubatureOptimal`, `isPoBOCubatureOptimal_iff_isPoBORiskOptimal`, `exists_isPoBOCubatureOptimal`, `isChanceConstrainedFeasible_of_isPoBOCubatureFeasible` |
| §5.1 Synthetic Function Benchmark | `numerical_result.tex` | [`Benchmarks.lean`](Papers/arxiv_2107_12593/Benchmarks.lean) | `synObjPoly`, `synConstrPoly`, `yieldMetricMin_synConstrPoly_eq`, `synPolyKinship10`, `exists_pobo_feasible_synBenchmark_eps_one_hundredth`, `not_isMomentBoundingFeasible_synBenchmark_eps_one_hundredth` |
| §5.2 MZI & §5.3 Microring Benchmarks | `numerical_result.tex` | [`PhotonicBenchmarks.lean`](Papers/arxiv_2107_12593/PhotonicBenchmarks.lean) | `mziCoupling`, `IsMZIChanceFeasible`, `isMZIChanceFeasible_of_isPoBOCubatureFeasible`, `exists_mzi_pobo_surrogate_witness`, `IsRingChanceFeasible`, `isRingChanceFeasible_iff_isChanceConstrainedFeasible`, `isRingChanceFeasible_of_isPoBOCubatureFeasible`, `exists_ring_pobo_surrogate_witness` |
