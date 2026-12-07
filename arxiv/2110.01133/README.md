# Lifetime Maximization for UAV-Enabled Cognitive-NOMA IoT Networks (`arXiv:2110.01133v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, problem equivalences, closed-form optimal power allocations, convex duality, transitive tournament decoding-order unification, and successive convex approximation (SCA) analysis in *Lifetime Maximization for UAV-Enabled Cognitive-NOMA IoT Networks: Joint Location, Power, and Decoding Order Optimization* (`arXiv:2110.01133v2`, `IEEEtran.tex`).

All declarations live strictly in `namespace Papers.arxiv_2110_01133` and are verified without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Five statement discrepancies identified in the source preprint—one outage-bound refutation under the stated complex-Gaussian MMSE model and four local statement typos—are formally documented with machine-checked counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes). Section V empirical simulation plots and the finite-precision numerical termination loops of Algorithms 1–3 (ellipsoid updates and CVX interior-point solver calls) are not formalized as executable software; all mathematical properties of the underlying optimization problems, closed-form solutions, Slater duality, subgradients, exhaustive-search global optimality, penalty equivalence, and SCA surrogates are proved in full.

## Source & Attribution

- **Title**: *Lifetime Maximization for UAV-Enabled Cognitive-NOMA IoT Networks: Joint Location, Power, and Decoding Order Optimization*
- **Author(s)**: Na Tang, Hongying Tang, Tho Le-Ngoc, Baoqing Li, Xiaobing Yuan
- **Copyright**: Copyright © 2021 Na Tang, Hongying Tang, Tho Le-Ngoc, Baoqing Li, Xiaobing Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.01133 (`arXiv:2110.01133v2`); arXiv cs.IT / math.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Mathematical Content | Source Sections |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2110_01133/Defs.lean) | System model, `IsFeasibleP1`/`P2`/`P2Lin`/`P2Loc`/`P3`, elementary equivalences, non-vacuity | Section II, Section III-A, Section IV-A |
| [`Outage.lean`](Papers/arxiv_2110_01133/Outage.lean) | Outage constraint `IsFeasibleP1Outage`, exponential & complex-Gaussian tail laws, additive exponential & complex-Gaussian sufficiency, conditional/unconditional counterexamples | Section II-A (Eq. (7), Eq. (9)) |
| [`OptimalPowerAndDuality.lean`](Papers/arxiv_2110_01133/OptimalPowerAndDuality.lean) | Minimal power `closedFormPower`, convexity/attainment, Lagrangian & repaired Lemma 2, KKT `qStar`, Slater duality, subgradients, global optimality | Section III-A–B, Algorithms 1–2, Appendix A |
| [`DecodingOrderEquiv.lean`](Papers/arxiv_2110_01133/DecodingOrderEquiv.lean) | Transitive tournament `alphaDigraph`, row-sum separation, `orderIndexPerm`, Propositions 1–4 unifying permutation & binary models | Section IV-A, Propositions 1–4, Appendices B–D |
| [`SuboptimalSCA.lean`](Papers/arxiv_2110_01133/SuboptimalSCA.lean) | Binary minimal power `closedFormPowerBinary`, smooth DC penalties, exact penalty equivalence, convex SCA surrogates, descent, Remark 3 | Sections IV-B–C, Algorithm 3, Remark 3 |

## Key Formalized Results

### System Model & Outage Analysis (`Defs.lean`, `Outage.lean`)
- **Elementary reformulations**: channel-gain vs. 3D distance vs. linearized adjacent distance sorting (`isChannelSorted_iff_isDistSorted`, `isDistSorted_iff_isLinearDistSorted`), log-QoS linearization (`qos_iff_linear`), lifetime epigraph inversion (`isFeasibleP1_iff_isFeasibleP2`), and `isFeasibleP2_iff_isFeasibleP2Lin`.
- **Outage sufficiency & model discrepancy**: exponential tail probability (`expMeasure_real_Ici`) and complex-Gaussian squared-norm tail (`complexGaussian_norm_sq_tail`), sufficiency of `allowablePower` under additive exponential channel-gain error (`outage_of_le_allowablePower`, `isFeasibleP1_implies_isFeasibleP1Outage`, witnessed by `exists_intended_feasibleP1Outage_fin2`), conditional and unconditional failure of the literal complex-Gaussian amplitude error decomposition (`outage_complex_gaussian_counterexample`, `outage_complex_gaussian_unconditional_counterexample`), and a tightened sufficient power bound `allowablePowerComplexGaussian` under the genuine complex-Gaussian MMSE model (`outage_complex_gaussian_sufficient`, `isFeasibleP1_complexGaussian_implies_isFeasibleP1Outage`, witnessed by `exists_intended_feasibleP1Outage_complexGaussian_fin2`; see [Formalization Notes](#formalization-notes)).

### Global Optimization Solution (`OptimalPowerAndDuality.lean`)
- **Minimal closed-form power (Lemma 1 / Appendix A)**: `lemma1_closedFormPower_eq`, `closedFormPower_le_of_qos`, `eq_closedFormPower_of_qos_eq`, and reduction to `IsFeasibleP2Loc` (`isFeasibleP2Loc_iff_exists_isFeasibleP2`).
- **Convexity & primal attainment**: `convexOn_locConstraints`, `convex_ineqFeasibleSet_locConstraints`, `exists_isMinOn_P2Loc_of_nonempty`, and `exists_min_P2Loc_of_feasible`.
- **Lagrangian & repaired Lemma 2**: `dualLagrangian_eq_ineqLagrangian`, unconditional upper bound `dualVal_ereal_lt_top` + counterexample `lemma2_literal_bddAbove_counterexample`, and sharp boundedness-from-below characterization `lemma2_bddBelow_iff_sum_eq_one` / `dualVal_ereal_ne_bot_iff_sum_eq_one`.
- **KKT, Slater strong duality & subgradients**: `dualLagrangian_eq_dualFn_add_sq`, `isMin_dualLagrangian_qStar`, `hasGradientAt_dualLagrangian_qStar`, `exists_dualOptimal_of_hasSlaterCondition`, `exists_primal_dual_optimal_of_hasSlaterCondition`, `dualNeg_subgradient`, and `sum_lam_E_subgradients`.
- **Global optimality via permutation search**: `isLeast_permOptVal_of_feasible`, `exists_perm_optVal_eq_globalInf`, and `exists_perm_optVal_eq_globalSup_P1`.

### Decoding Order Unification (`DecodingOrderEquiv.lean`)
- **Tournament structure & Remark 2**: `alpha_mul_le_of_isBinaryOrder` and `isTournament_and_isTrans_alphaDigraph`.
- **Row-sum separation & rank map (Appendix B Lemmas 3–4)**: `lemma01_rowSum_abs_diff_ge_one`, `orderIndexPerm`, `lemma02_alpha_eq_one_iff_orderIndex_lt`, and `lemma02_alpha_eq_zero_iff_orderIndex_le`.
- **Exact equivalence (Propositions 1–4, Appendices B–D)**: `prop1_qos_iff_orderIndex_qos`, `prop2_P3_to_P2`, `prop3_P2_to_P3`, `prop4_feasibleObjectiveSet_eq`, `prop4_sInf_eq`, and `prop4_isLeast_iff`.

### Smooth Penalty Reformulation & SCA (`SuboptimalSCA.lean`)
- **Minimal binary power**: `closedFormPowerBinary_eq_closedFormPower`, `closedFormPowerBinary_qos_eq`, `isFeasibleP3_optPower_minimal`, and `isFeasibleP3_iff_reduced`.
- **Smooth DC penalty & exact equivalence**: `smoothSIC_iff_sicOrder`, `isDC_gSmooth`, `isDC_varphiPenalty`, `isFeasiblePenalty_to_isFeasibleSubprob2`, `penalty_exact_equiv`, and `penalty_exact_isLeast_iff` (strengthening the paper's threshold condition `ρ₁ ≥ ρ₁*, ρ₂ ≥ ρ₂*` to hold for *all* `ρ₁ > 0, ρ₂ > 0` at fixed `f`).
- **SCA convexification, majorization & Remark 3**: `sca_phi_literal_counterexample`, `sca_phi_literal_feasible_counterexample`, repaired `phiUpperRepaired` (`sca_phi_repaired_le`), `sca_dc_ineq`, `sca_varphi_le`, `convex_problem37`, corrected upper-bound/monotone descent theorem `sca_problem37_upper_bound_and_descent` with `sca_problem37_literal_lower_bound_counterexample`, and repaired initial-point condition `remark3_repaired_necessary` with `remark3_literal_counterexample` and `remark3_index_counterexample`.

## Canonical Upstream Carriers Used

- `EuclideanSpace ℝ (Fin 2)` (`Mathlib.Analysis.InnerProductSpace.PiL2`) for UAV and IoT device coordinates.
- `Equiv.Perm (Fin K)` (`Mathlib.GroupTheory.Perm.Basic`) for SIC decoding permutations.
- `ProbabilityTheory.expMeasure` and `ProbabilityTheory.gaussianReal` (`Mathlib.Probability.Distributions.*`) for exponential fading and Gaussian error components.
- `TauCeti.ineqFeasibleSet`, `TauCeti.ineqLagrangian`, `TauCeti.HasSlaterCondition`, `TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition` (`PaperLib.Optimization.Convex.FenchelRockafellar`) and `TauCeti.hasGradientAt_norm_sq_sub` (`TauCeti.Analysis.Calculus.Gradient`) for convex duality and gradients.
- `Digraph.IsTournament` (`PaperLib.Combinatorics.Digraph.Tournament`) for binary decoding-order tournaments.
- `NonsmoothOptimization.IsDC` (`PaperLib.Optimization.NonsmoothOptimization.DifferenceOfConvex`) for difference-of-convex penalty functions.

## Verification

```bash
lake build Papers_arxiv_2110_01133
lake exe axioms --module Papers.arxiv_2110_01133.SuboptimalSCA
```

## Formalization Notes

The notes below document five statement discrepancies identified during the formalization of Na Tang, Hongying Tang, Tho Le-Ngoc, Baoqing Li, and Xiaobing Yuan, *Lifetime Maximization for UAV-Enabled Cognitive-NOMA IoT Networks: Joint Location, Power, and Decoding Order Optimization* (`arXiv:2110.01133v2`, `IEEEtran.tex`). Items 2–5 are local statement typos that are directly repairable without altering the underlying optimization model; Item 1 refutes the outage sufficiency claim of Eq. (9) under the paper's complex-Gaussian MMSE channel model (both conditionally and unconditionally) and provides both (a) exact validation of Eq. (9) under an additive exponential power-gain error model and (b) a tightened sufficient bound under the original complex-Gaussian MMSE model. Once the corresponding statements are stated sharply, the main deterministic optimization and algorithmic results remain valid. Each item below is accompanied by a machine-checked counterexample and a repaired theorem proved under standard Lean axioms.

---

### 1. Outage Bound Under Complex-Gaussian Amplitude vs. Additive Exponential Power-Gain Uncertainty

- **Source location**: Eq. (7) and Eq. (9), Section II-A (`IEEEtran.tex:342–350, 407–413, 428`, `arXiv:2110.01133v2`).
- **Discrepancy**: At `IEEEtran.tex:344–349`, the channel coefficient is decomposed additively as $c_{\mathrm{p},k} = \breve{c}_{\mathrm{p},k} + \Delta c_{\mathrm{p},k}$ with uncorrelated circularly symmetric complex Gaussian components $\breve{c}_{\mathrm{p},k} \sim \mathcal{CN}(0, 1 - \sigma_e^2)$ and $\Delta c_{\mathrm{p},k} \sim \mathcal{CN}(0, \sigma_e^2)$, and line 349 states the three valid marginal exponential PDFs of the channel power gains $z_k = \lvert c_{\mathrm{p},k}\rvert^2$, $\tilde{z}_{\mathrm{p},k} = \lvert\breve{c}_{\mathrm{p},k}\rvert^2$, and $\Delta z_{\mathrm{p},k} = \lvert\Delta c_{\mathrm{p},k}\rvert^2$ (also shifting variance notation from $\sigma_e^2$ at line 346 to $\varepsilon_p^2$ at lines 349, 412, and 428). However, the sufficient instantaneous power bound in Eq. (9) (`IEEEtran.tex:407–413`, which also writes $z_{\pi(m)}$ for the estimate in the denominator of Eq. (9) and line 428) implicitly drops the cross-term $2\operatorname{Re}(\breve{c}_{\mathrm{p},k}\,\overline{\Delta c_{\mathrm{p},k}})$ from $\lvert \breve{c}_{\mathrm{p},k} + \Delta c_{\mathrm{p},k}\rvert^2 = \lvert\breve{c}_{\mathrm{p},k}\rvert^2 + \lvert\Delta c_{\mathrm{p},k}\rvert^2 + 2\operatorname{Re}(\breve{c}_{\mathrm{p},k}\,\overline{\Delta c_{\mathrm{p},k}})$. Under the stated complex-Gaussian amplitude decomposition $c = \hat{c} + \Delta c$, the cross-term $2\operatorname{Re}(\hat{c}\,\overline{\Delta c})$ causes $\lvert c\rvert^2 - \lvert\hat{c}\rvert^2$ to follow a non-central quadratic form rather than an exponential law, so the allowable-power formula `allowablePower` in Eq. (9) fails to enforce the outage constraint Eq. (7) ($\Pr\{p\lvert c\rvert^2 \ge I_{\mathrm{th}}\} \le \varrho$) both conditionally and unconditionally.
- **Lean counterexamples**:
  - Conditional: [`Papers.arxiv_2110_01133.outage_complex_gaussian_counterexample`](Papers/arxiv_2110_01133/Outage.lean) constructs $\hat{c} = 10$, $\varepsilon_p^2 = 1/100$, $\varrho = 1/1000$, $I_{\mathrm{th}} = 1$, $P_{\max} = 1$, and $\Delta c \sim \mathcal{CN}(0, \varepsilon_p^2)$ (modeled as a product of two real $\mathcal{N}(0, 1/200)$ coordinates) and proves $\varrho < \Pr\{I_{\mathrm{th}} \le p\lvert \hat{c} + \Delta c\rvert^2\}$ for $p = \mathrm{allowablePower}(P_{\max}, I_{\mathrm{th}}, \varepsilon_p^2, \varrho, \lvert\hat{c}\rvert^2) > 0$.
  - Unconditional: [`Papers.arxiv_2110_01133.outage_complex_gaussian_unconditional_counterexample`](Papers/arxiv_2110_01133/Outage.lean) constructs the full joint MMSE distribution $(\breve{c}, \Delta c) \sim \mathcal{CN}(0, 1 - \varepsilon_p^2) \otimes \mathcal{CN}(0, \varepsilon_p^2)$ with $\varepsilon_p^2 = 10^{-4}$, $\varrho = 10^{-3}$, $I_{\mathrm{th}} = 1/4$, $P_{\max} = 1$, and adaptive $p(\breve{c}) = \mathrm{allowablePower}(P_{\max}, I_{\mathrm{th}}, \varepsilon_p^2, \varrho, \lvert\breve{c}\rvert^2) > 0$, and proves $\varrho < \Pr\{I_{\mathrm{th}} \le p(\breve{c})\lvert \breve{c} + \Delta c\rvert^2\}$.
- **Sharp repairs**:
  - *Additive exponential power-gain model*: under $Z = \hat{z} + \Delta Z$ with $\Delta Z \sim \mathrm{Exp}(\varepsilon_p^{-2})$ and $\hat{z} \ge 0$, [`outage_of_le_allowablePower`](Papers/arxiv_2110_01133/Outage.lean) and [`isFeasibleP1_implies_isFeasibleP1Outage`](Papers/arxiv_2110_01133/Outage.lean) prove that $0 \le p \le \mathrm{allowablePower}(P_{\max}, I_{\mathrm{th}}, \varepsilon_p^2, \varrho, \hat{z})$ implies $\Pr\{I_{\mathrm{th}} \le p Z\} \le \varrho$.
  - *Genuine complex-Gaussian MMSE model*: using the exact Rayleigh-squared tail law $\Pr\{r \le \lvert \Delta c\rvert^2\} = \exp(-r / \varepsilon_p^2)$ ([`complexGaussian_norm_sq_tail`](Papers/arxiv_2110_01133/Outage.lean)) and $\lvert \hat{c} + \Delta c\rvert^2 \le (1 + \delta)\lvert\hat{c}\rvert^2 + (1 + \delta^{-1})\lvert\Delta c\rvert^2$ for any $\delta > 0$, [`outage_complex_gaussian_sufficient`](Papers/arxiv_2110_01133/Outage.lean) and [`isFeasibleP1_complexGaussian_implies_isFeasibleP1Outage`](Papers/arxiv_2110_01133/Outage.lean) (witnessed by [`exists_intended_feasibleP1Outage_complexGaussian_fin2`](Papers/arxiv_2110_01133/Outage.lean)) prove that $0 \le p \le \mathrm{allowablePowerComplexGaussian}(P_{\max}, I_{\mathrm{th}}, \varepsilon_p^2, \varrho, \delta, \lvert\hat{c}\rvert^2) = \min\{P_{\max}, I_{\mathrm{th}} / ((1 + \delta)\lvert\hat{c}\rvert^2 - (1 + \delta^{-1})\varepsilon_p^2\ln\varrho)\}$ enforces $\Pr\{I_{\mathrm{th}} \le p\lvert \hat{c} + \Delta c\rvert^2\} \le \varrho$.

---

### 2. Boundedness Direction in Lemma 2

- **Source location**: Lemma 2 (`IEEEtran.tex:523–529`, `arXiv:2110.01133v2`).
- **Discrepancy**: The literal statement of Lemma 2 asserts that for the dual function $f(\lambda, \mu, v) = \min_{\zeta, \mathbf{q}} \mathcal{L}(\zeta, \mathbf{q}, \lambda, \mu, v)$ to be bounded *from above* ($f(\lambda, \mu, v) < +\infty$), it must hold that $\sum_{m=1}^K \lambda_m E_{\pi(m)} = 1$, and its proof states that $f(\lambda, \mu, v) \to +\infty$ when $\sum_{m=1}^K \lambda_m E_{\pi(m)} \ne 1$. In fact, because the minimization over $(\zeta, \mathbf{q})$ satisfies $f(\lambda, \mu, v) \le \mathcal{L}(0, \mathbf{0}, \lambda, \mu, v) < +\infty$, the upper bound $f < +\infty$ holds unconditionally; when $\sum_{m=1}^K \lambda_m E_{\pi(m)} \ne 1$, letting $\zeta \to +\infty$ (if $\sum \lambda_m E_{\pi(m)} > 1$) or $\zeta \to -\infty$ (if $\sum \lambda_m E_{\pi(m)} < 1$) sends $\mathcal{L} \to -\infty$, making $f = -\infty$ (unbounded *from below*).
- **Lean counterexamples**:
  - [`Papers.arxiv_2110_01133.dualVal_ereal_lt_top`](Papers/arxiv_2110_01133/OptimalPowerAndDuality.lean) proves `dualValEReal < ⊤` unconditionally.
  - [`Papers.arxiv_2110_01133.lemma2_literal_bddAbove_counterexample`](Papers/arxiv_2110_01133/OptimalPowerAndDuality.lean) exhibits a strictly positive feasible two-device instance (`Fin 2`) with $\lambda = \mu = v = 0$ where $\sum_m \lambda_m E_{\pi(m)} = 0 \ne 1$ yet `dualValEReal < ⊤` and in fact `dualValEReal = ⊥`.
- **Sharp repair**: [`lemma2_bddBelow_iff_sum_eq_one`](Papers/arxiv_2110_01133/OptimalPowerAndDuality.lean) and [`dualVal_ereal_ne_bot_iff_sum_eq_one`](Papers/arxiv_2110_01133/OptimalPowerAndDuality.lean) prove that for $\lambda \ge 0$, $\mu \ge 0$ and positive channel/QoS parameters, $\mathcal{L}(\cdot, \cdot, \lambda, \mu, v)$ is bounded *from below* (equivalently $f > -\infty$) if and only if $\sum_m \lambda_m E_{\pi(m)} = 1$.

---

### 3. Quadratic Exponent Typo in the Penalty Surrogate $\bar{\phi}$ (Eq. (35))

- **Source location**: Eq. (35) (`IEEEtran.tex:815–817`, `arXiv:2110.01133v2`).
- **Discrepancy**: Line 816 defines the SCA upper bound $\bar{\phi}$ for $\phi(\alpha) = \sum_{k,j} (\alpha_{k,j} - \alpha_{k,j}^2)$ as
  $$\bar{\phi}_{\mathrm{lit}}(\alpha; \bar{\alpha}) = \sum_{k,j} \bigl(\alpha_{k,j}^2 + \bar{\alpha}_{k,j}^2 - 2\bar{\alpha}_{k,j}\alpha_{k,j}\bigr) = \sum_{k,j} (\alpha_{k,j} - \bar{\alpha}_{k,j})^2,$$
  writing $\alpha_{k,j}^2$ instead of $\alpha_{k,j}$ in the first term. Because $\bar{\phi}_{\mathrm{lit}}(\bar{\alpha}; \bar{\alpha}) = 0$, it fails to majorize $\phi(\bar{\alpha})$ whenever $\bar{\alpha}$ has any entry in $(0, 1)$.
- **Lean counterexamples**: [`Papers.arxiv_2110_01133.sca_phi_literal_counterexample`](Papers/arxiv_2110_01133/SuboptimalSCA.lean) (for all $K > 0$ at $\alpha = \bar{\alpha} = 1/2$) and [`sca_phi_literal_feasible_counterexample`](Papers/arxiv_2110_01133/SuboptimalSCA.lean) (for $K \ge 2$ on a matrix satisfying zero diagonal, complementarity, linear transitivity, and $0 \le \alpha \le 1$) prove `phiUpperLiteral α α < phiPenalty α`.
- **Sharp repair**: Using the first-order Taylor over-estimator of $-\alpha_{k,j}^2$ gives [`phiUpperRepaired`](Papers/arxiv_2110_01133/SuboptimalSCA.lean), $\bar{\phi}(\alpha; \bar{\alpha}) = \sum_{k,j}(\alpha_{k,j} + \bar{\alpha}_{k,j}^2 - 2\bar{\alpha}_{k,j}\alpha_{k,j})$, for which [`sca_phi_repaired_le`](Papers/arxiv_2110_01133/SuboptimalSCA.lean), [`sca_phi_repaired_self`](Papers/arxiv_2110_01133/SuboptimalSCA.lean), and [`convexOn_phiUpperRepaired`](Papers/arxiv_2110_01133/SuboptimalSCA.lean) prove global affine majorization and exactness at $\bar{\alpha}$.

---

### 4. Feasible Set Inclusion and Bound Direction for Problem (37)

- **Source location**: Problem (34) and Problem (37) (`IEEEtran.tex:842–844`, `arXiv:2110.01133v2`).
- **Discrepancy**: Lines 842–844 claim that the feasible set of the convexified SCA Problem (37) is a subset of the feasible set of the penalized Problem (34) and therefore yields a *lower bound* on the optimal value of Problem (34). In fact, Problem (37) retains the exact same constraint set (`IsFeasiblePenalty`) as Problem (34) and replaces the non-convex penalty terms in the objective by convex global upper bounds $\bar{\phi}$ and $\bar{\varphi}$. Consequently, both problems have the identical feasible set and the optimal value of Problem (37) is an *upper bound* on the optimal value of Problem (34), guaranteeing monotone descent along SCA iterates rather than a lower bound.
- **Lean counterexample**: [`Papers.arxiv_2110_01133.sca_problem37_literal_lower_bound_counterexample`](Papers/arxiv_2110_01133/SuboptimalSCA.lean) exhibits a strictly feasible two-device instance (`Fin 2`) with $\rho_1 = \rho_2 = 1$ and feasible expansion point $(\bar{q}, \bar{\alpha})$ where the infimum of Problem (37) is strictly greater than the infimum of Problem (34).
- **Sharp repair**: [`sca_problem37_upper_bound_and_descent`](Papers/arxiv_2110_01133/SuboptimalSCA.lean) proves pointwise majorization, equality at $(\bar{q}, \bar{\alpha})$, the infimum upper-bound inequality $\inf(\text{Problem 34}) \le \inf(\text{Problem 37})$, and monotone objective descent at any surrogate minimizer.

---

### 5. Parameter Inversion and Index Shift in Remark 3

- **Source location**: Remark 3, Eq. (38) (`IEEEtran.tex:873–883`, `arXiv:2110.01133v2`).
- **Discrepancy**: Line 880 states the necessary feasibility condition for the initial point $(\mathbf{q}^0, \bm{\alpha}^0)$ in Algorithm 3 as
  $$\frac{\rho_0 (2^{r^*} - 1) 2^{r^*(K - f^0(k))}}{\sigma^2} \bigl(H^2 + \lVert \mathbf{q}^0 - \mathbf{w}_{f^0(k)}\rVert^2\bigr) \le \tilde{P}_{f^0(k)}.$$
  Comparing against the closed-form power coefficient $c_{f(k)} = \frac{(2^{r^*} - 1)\sigma^2}{\rho_0} 2^{(K - f(k))r^*}$ and the peak-power constraint $c_{f(k)}(H^2 + \lVert \mathbf{q} - \mathbf{w}_k\rVert^2) \le \tilde{P}_k$, line 880 both inverts $\sigma^2/\rho_0$ to $\rho_0/\sigma^2$ and shifts the device arguments from $(\mathbf{w}_k, \tilde{P}_k)$ to $(\mathbf{w}_{f^0(k)}, \tilde{P}_{f^0(k)})$.
- **Lean counterexamples**:
  - [`Papers.arxiv_2110_01133.remark3_literal_counterexample`](Papers/arxiv_2110_01133/SuboptimalSCA.lean) shows that on a genuinely `IsFeasibleP3`-feasible two-device instance with $\rho_0 = 10 \ne 1 = \sigma^2$, the inverted factor $\rho_0/\sigma^2$ fails both with and without the index shift $k \mapsto f^0(k)$.
  - [`Papers.arxiv_2110_01133.remark3_index_counterexample`](Papers/arxiv_2110_01133/SuboptimalSCA.lean) shows that even after correcting $\rho_0/\sigma^2$ to $\sigma^2/\rho_0$, evaluating at $(\mathbf{w}_{f^0(k)}, \tilde{P}_{f^0(k)})$ instead of $(\mathbf{w}_k, \tilde{P}_k)$ still fails at a genuinely feasible point.
- **Sharp repair**: [`remark3_repaired_necessary`](Papers/arxiv_2110_01133/SuboptimalSCA.lean) proves the exact necessary condition $c_{f^0(k)}(H^2 + \lVert \mathbf{q}^0 - \mathbf{w}_k\rVert^2) \le \tilde{P}_k$ for all $k$ whenever $(\mathbf{q}^0, \bm{\alpha}^0)$ admits any `IsFeasibleP3`-feasible $(\zeta, \mathbf{p})$.
