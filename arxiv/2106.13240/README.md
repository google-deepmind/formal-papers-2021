# Multiperiod Optimal Electricity and Gas Flow (`arXiv:2106.13240v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sleiman Mhanna, Isam Saedi, and Pierluigi Mancarella, *Iterative LP-based Methods for the Multiperiod Optimal Electricity and Gas Flow Problem*, `arXiv:2106.13240v1` (DOI [`10.1109/TPWRS.2021.3092760`](https://doi.org/10.1109/TPWRS.2021.3092760)).

## Formalization Notes

All line numbers, labels, and compiled equation/footnote numbers below refer to the compiled LaTeX source of `arXiv:2106.13240v1` (`Iterative_LP-based_Methods_for_the_MOEGF.tex`).

### 1. Asymmetric Domain Condition for `conv(U)` (`(24a)`–`(24f)`, `\eqref{convU}`, Section IV-B)

- **Source location**: Section IV-B, equations `(24a)`–`(24f)` (``), lines 394–407, and Footnote 7 (`"This formulation is valid for \underline{x} < 0 and \overline{x} > 0."`, line 407, `arXiv:2106.13240v1`).
- **Note**: Footnote 7 states that the six-inequality polyhedron `(24a)`–`(24f)` is a valid outer envelope of `U = {(x, x |x|) | x ∈ [\underline{x}, \overline{x}]}` for arbitrary `\underline{x} < 0 < \overline{x}`. However, for strongly asymmetric intervals:
  - When `\overline{x} > (1 + √2)(-\underline{x})`, inequality `(24e)` (`u ≤ -2 x \underline{x} + \underline{x}^2`) cuts off the endpoint `(\overline{x}, \overline{x}^2)`.
  - When `-\underline{x} > (1 + √2)\overline{x}`, inequality `(24b)` (`u ≥ 2 x \overline{x} - \overline{x}^2`) cuts off the endpoint `(\underline{x}, -\underline{x}^2)`.
- **Lean counterexample**: [`convUPoly_asymmetric_counterexample`](Papers/arxiv_2106_13240/PolyhedralEnvelopes.lean) shows that `(3, 3 |3|) = (3, 9) ∉ convUPoly (-1) 3` (violating `(24e)`) and `(-3, -3 |-3|) = (-3, -9) ∉ convUPoly (-3) 1` (violating `(24b)`), while `-1 < 0 < 3` and `-3 < 0 < 1` satisfy the source's stated assumption.
- **Formalized statement**: [`mem_convUPoly_mul_abs_iff`](Papers/arxiv_2106_13240/PolyhedralEnvelopes.lean) proves the exact necessary and sufficient condition for `\underline{x} < 0 < \overline{x}`:
  ```lean
  (∀ x ∈ Icc xl xu, (x, x * |x|) ∈ convUPoly xl xu) ↔
    -xl ≤ (1 + Real.sqrt 2) * xu ∧ xu ≤ (1 + Real.sqrt 2) * (-xl)
  ```
  In particular, [`mem_convUPoly_mul_abs_symmetric`](Papers/arxiv_2106_13240/PolyhedralEnvelopes.lean) proves that `(24a)`–`(24f)` holds unconditionally on symmetric pipeline intervals `[-\overline{\phi}_{mn}, \overline{\phi}_{mn}]` (`0 < \overline{\phi}_{mn}`), which is the case actually used in `(27e)` (``).

### 2. Supporting-Halfspace Sign in Algorithm 1 (`(28c)`–`(28e)`, `\eqref{OEGF_Taylor_eq_elec_eq}`–`\eqref{OEGF_Taylor_eq_elec_ri}`, Section V)

- **Source location**: Section V, Algorithm 1 (``), equations `(28c)`–`(28e)` (``–``), lines 486–496, and line 5 of Algorithm 1 (`"if h_i(x^{(k+1)}) < 0"`), together with the accompanying discussion on lines 525–531 (`arXiv:2106.13240v1`).
- **Note**: For the strengthened-DC power flow constraints `(1g)`–`(1h)`, letting `q(θ) = 0.5 g θ^2 + b θ` with `g > 0`:
  - Under the residual sign `h_i(p, θ) = p - q(θ)` (matching the convex relaxation `(3)`–`(4)` `p ≥ q(θ)`, i.e., `h_i ≥ 0`), equation `(28c)` (`h_i(x^{(k)}) + ∇h_i(x^{(k)})^T (x - x^{(k)}) = r_i` with `r_i ≥ 0`) and line 5 (`h_i(x^{(k+1)}) < 0`) are already sign-consistent, because convexity of `q` gives `p - (q(θ^{(k)}) + q'(θ^{(k)})(θ - θ^{(k)})) ≥ p - q(θ) = 0` on every feasible operating point. However, inequality `(28d)` reads `h_i(x^{(κ)}) + ∇h_i(x^{(κ)})^T (x - x^{(κ)}) ≤ 0`, i.e., `p ≤ q(θ^{(κ)}) + q'(θ^{(κ)})(θ - θ^{(κ)})`. Because `q` is strictly convex, `q(θ) > q(θ^{(κ)}) + q'(θ^{(κ)})(θ - θ^{(κ)})` for all `θ ≠ θ^{(κ)}`, so `(28d)` cuts off every feasible operating point `(θ, q(θ))` with `θ ≠ θ^{(κ)}`.
  - Under the opposite residual sign `h_i(p, θ) = q(θ) - p`, `(28d)` is the valid outer-approximation halfspace `q(θ^{(κ)}) + q'(θ^{(κ)})(θ - θ^{(κ)}) ≤ p`; however, `(28c)` states `(q(θ^{(k)}) - p^{(k)}) + q'(θ^{(k)})(θ - θ^{(k)}) - (p - p^{(k)}) = r_i`, so together with `(28e)` (`r_i ≥ 0`) and convexity of `q` it forces `h_i(x^{(k+1)}) = q(θ^{(k+1)}) - p^{(k+1)} ≥ r_i ≥ 0` (strictly positive whenever `θ^{(k+1)} ≠ θ^{(k)}`), which means the line 5 trigger `h_i(x^{(k+1)}) < 0` can never hold.
- **Lean counterexample**: [`smilp_cut_sign_counterexample`](Papers/arxiv_2106_13240/TaylorGradients.lean) proves on the feasible network instance `sampleNetwork` / `sampleDispatch` (`g = 2`, `b = 10`, `(θ, p) = (1, 11)`) that `sampleDispatch` satisfies `(1g)` (`elecFwdResidual = 0`), while the linearization `(28d)` at `(θ_0, p_0) = (0, 0)` evaluates to `11 - 10 = 1 > 0`, violating `≤ 0`. [`smilp_cut_sign_dichotomy`](Papers/arxiv_2106_13240/TaylorGradients.lean) proves both halves of the sign-convention dichotomy generally for any `g > 0`.
- **Formalized statement**: [`elecFwdTaylor_nonneg_of_feasible`](Papers/arxiv_2106_13240/TaylorGradients.lean), [`elecRevTaylor_nonneg_of_feasible`](Papers/arxiv_2106_13240/TaylorGradients.lean), [`isSmilpRepaired_elec_of_isFeasible`](Papers/arxiv_2106_13240/IterativeAlgorithms.lean), [`isSmilpRepaired_moegf_of_isMoegfFeasible`](Papers/arxiv_2106_13240/IterativeAlgorithms.lean), and [`isSmilpRepaired_nonstationary_sampleDispatch`](Papers/arxiv_2106_13240/IterativeAlgorithms.lean) show that under `h_i(p, θ) = p - q(θ)` keeping `(28c)` as `= r_i` (`r_i ≥ 0`) and reversing only `(28d)` to `≥ 0`, every feasible point satisfies all accumulated cuts `(28d)` and non-stationary linearizations `(28c)` with nonnegative slack `r_i ≥ 0`, while `h_i(x^{(k+1)}) < 0` accurately flags strictly violated iterates for cut insertion.

### Formalization Notes (Non-Breaking Source Typos)

- Equation `(6)` (``, line 318, `arXiv:2106.13240v1`): `\phi_{mn}` omits superscript `t`, meaning `\phi_{mn}^t`.
- Problem `(22b)` (``, line 367, `arXiv:2106.13240v1`): omits `\cref{OEGF_averageflow}` (`(1n)`) from the listed common constraints; formalized in `IsMicpFeasible` with `pipe_avg_flow` (`(1n)`) included as in `(1)` and `(27b)`.
- Equation `(27e)` (``, lines 456–457, `arXiv:2106.13240v1`): omits outer parentheses around `conv((\wp_m^t)^2) - conv((\wp_n^t)^2)` multiplied by `\Phi_{mn}`.

## Source & Attribution

- **Title**: *Iterative LP-based Methods for the Multiperiod Optimal Electricity and Gas Flow Problem*
- **Author(s)**: Sleiman Mhanna, Isam Saedi, Pierluigi Mancarella
- **Copyright**: Copyright © 2021 Sleiman Mhanna, Isam Saedi, Pierluigi Mancarella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.13240 (`arXiv:2106.13240v1`); DOI: https://doi.org/10.1109/TPWRS.2021.3092760; arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems live inside `namespace Papers.arxiv_2106_13240` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Formalized mathematical content**:
  - Full multiperiod optimal electricity and gas flow (MOEGF) MINLP `(1a)`–`(1ab)`, physical parameters (`piBranchG`, `piBranchB`, `weymouthFriction`, `compressibilityFactor`, `weymouthCoeff`, `linepackCoeff`), non-pipe operational characterization `(1s)`–`(1ab)` (`nonPipe_dir_one_spec`, `nonPipe_dir_zero_spec`, `comp_dir_one_eq`, `comp_dir_zero_eq`), general MINLP equivalence `(2a)`–`(2e)` (`GeneralMinlp`, `moegfGeneralMinlp`, `isMoegfFeasible_iff_generalMinlp`), and non-degenerate coupled witness `sampleNetwork` / `sampleDispatch`.
  - Theorem 1 (``): positive semidefiniteness of the `2 × 2` Hessian `(21)`, convexity of `f(x, y) = -xy / (x + y)` on `ℝ_{++}^2`, convexity of `epi f`, and convexity of the relaxed average-pressure constraint `(20)`.
  - Bidirectional Weymouth MISOCP reformulation `(5)`–`(19)` targeting `PaperLib`'s `ProperCone.secondOrderCone` (`weymouth_iff_binary_alt`, `binary_alt_iff_lifted_soc_eq`, `lifted_soc_eq_mem_secondOrderCone`, `isMicpFeasible_mem_secondOrderCone`), MICP relaxation `(22a)`–`(22b)` lower bound (`micp_relaxation_lower_bound`), and strict-relaxation witness `micpStrictGapExample`.
  - Polyhedral outer envelopes `conv(V)` `(23a)`–`(23b)` (`TauCeti.IsConvexPolyhedron` containing `convexHull ℝ` of the graph), `conv(U)` `(24a)`–`(24f)` (with repaired necessary and sufficient asymmetry bounds `mem_convUPoly_mul_abs_iff`, unconditional symmetric case `mem_convUPoly_mul_abs_symmetric`, and counterexamples), and `conv(W)` `(25a)`–`(25f)` (via Theorem 1 and submodularity).
  - Lifted Ben-Tal–Nemirovski / Mhanna rotated-SOC outer polyhedron `(26)` (`IsBtnLorentzLifted`, inner cone inclusion `mem_rsocLiftedPolyhedron_of_mem_rotatedSecondOrderCone`, outer-approximation accuracy bounds `norm_le_of_mem_lorentz2DLiftedPolyhedron` and `sq_add_sq_le_of_mem_rsocLiftedPolyhedron`), canonical generator-pair partition `canonicalGenPairPartition` (`N = ⌊|G|/2⌋ + ⌈|G|/2 - ⌊|G|/2⌋⌉`, `nat_pair_count_eq_floor_ceil`, `oddFiveGenPairPartition`), and the LP relaxation `OEGF_Poly` `(27a)`–`(27g)` lower bound (`poly_relaxation_lower_bound`, `poly_relaxation_lower_bound_canonical`).
  - Iterative MILP-based (`Alg_SMILP`, `(28a)`–`(29c)`) and iterative LP-based steering (`Alg_SLPH`, `(30a)`–`(30b)`) subproblem formulations, explicit electrical and gas coordinate Fréchet gradients (`moegfElecGrad`, `moegfGasGrad`, `hasFDerivAt_moegfElecGrad`, `hasFDerivAt_moegfGasGrad`), polyhedral-LP penalized objectives (`smilpPolyObj`, `slphPolyObj`) and `ℓ₁` epigraph linearization (`abs_penalty_epigraph_iff`), two-constraint gas step-size penalty updates (`updateAlphaTwo`, `smilpStepState_alpha_bounds`), Phase II steering invariants (`slphStepPhase2_target_binary`), non-stationary and stationary subproblem feasibility (`isSmilpRepaired_elec_of_isFeasible`, `isSmilpRepaired_nonstationary_sampleDispatch`), exact termination recovery (`smilp_phaseII_exact_feasible`, `slph_termination_feasible`, `slph_moegf_termination_of_steeringPenalty_eq_zero`), supporting-halfspace sign analysis, and Section VII optimality gap metrics `Ogap` and `ROgap`.
- **Empirical sections excluded**: Section VII runtime/benchmark tables (`Tables I–VI`) and case-study solver backtests (test cases A, B, C1–C3) report numerical benchmarks rather than mathematical theorems and are not formalized.
- **Discrepancies documented**: See `## Formalization Notes` for two mathematical statement discrepancies identified in `arXiv:2106.13240v1` (regarding asymmetric bounds in `(24a)`–`(24f)` / Footnote 7 and supporting-halfspace signs in Algorithm 1 `(28c)`–`(28e)` / line 5), both proved via compiling counterexamples alongside amended statements.

## Module Structure

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [Model.lean](Papers/arxiv_2106_13240/Model.lean) | Section II (`OEGF`, `(1a)`–`(1ab)`) | `MoegfNetwork`, `MoegfDispatch`, `IsMoegfFeasible`, `nonPipe_dir_one_spec`, `nonPipe_dir_zero_spec`, `comp_dir_one_eq`, `comp_dir_zero_eq`, `isMoegfFeasible_sampleDispatch` |
| [GeneralForm.lean](Papers/arxiv_2106_13240/GeneralForm.lean) | Section II (`OEGF_Generalproblem`, `(2a)`–`(2e)`) | `GeneralMinlp`, `MoegfCoord`, `MoegfLinIdx`, `moegfLinRow`, `moegfLinRhs`, `moegfGeneralMinlp`, `isMoegfFeasible_iff_generalForm`, `isMoegfFeasible_iff_generalMinlp`, `isFeasible_sampleGeneralMinlp` |
| [AveragePressureConvex.lean](Papers/arxiv_2106_13240/AveragePressureConvex.lean) | Section III (`Averagepressure_convex`, `OEGF_MISOCP`, `(3)`–`(22b)`) | `avgPressureHessian_posSemidef`, `convexOn_avgPressureRatio`, `convex_epigraph_avgPressureRatio`, `convex_avgPressure_ineq_set`, `weymouth_iff_binary_alt`, `binary_alt_iff_lifted_soc_eq`, `lifted_soc_eq_mem_secondOrderCone`, `isMicpFeasible_mem_secondOrderCone`, `micp_relaxation_lower_bound`, `micpStrictGapExample` |
| [PolyhedralEnvelopes.lean](Papers/arxiv_2106_13240/PolyhedralEnvelopes.lean) | Sections IV-A–IV-C (`convV`, `convU`, `convW`, `(23a)`–`(25f)`) | `isConvexPolyhedron_convVPoly`, `convexHull_graph_sq_subset_convVPoly`, `isConvexPolyhedron_convUPoly`, `mem_convUPoly_mul_abs_iff`, `mem_convUPoly_mul_abs_symmetric`, `convUPoly_asymmetric_counterexample`, `isConvexPolyhedron_convWPoly`, `mem_convWPoly_avgPressureRatio` |
| [PolyhedralRelaxation.lean](Papers/arxiv_2106_13240/PolyhedralRelaxation.lean) | Sections IV-D–IV-E (`RSOC_Obj`, `OEGF_Poly`, `(26)`–`(27g)`) | `mem_rsocLiftedPolyhedron_of_mem_rotatedSecondOrderCone`, `norm_le_of_mem_lorentz2DLiftedPolyhedron`, `sq_add_sq_le_of_mem_rsocLiftedPolyhedron`, `nat_pair_count_eq_floor_ceil`, `canonicalGenPairPartition`, `oddFiveGenPairPartition_spec`, `poly_relaxation_lower_bound`, `poly_relaxation_lower_bound_canonical`, `isPolyFeasible_sampleDispatch` |
| [TaylorGradients.lean](Papers/arxiv_2106_13240/TaylorGradients.lean) | Section V (`(28c)`–`(28f)`, supporting cuts) | `hasDerivAt_mul_abs`, `elecFwdResidual_sub_taylor`, `elecFwdTaylor_nonneg_of_feasible`, `elecRevTaylor_nonneg_of_feasible`, `moegfElecGrad_taylor_inl`, `moegfGasGrad_taylor_inl`, `hasFDerivAt_moegfElecGrad`, `hasFDerivAt_moegfGasGrad`, `smilp_cut_sign_dichotomy`, `smilp_cut_sign_counterexample` |
| [IterativeAlgorithms.lean](Papers/arxiv_2106_13240/IterativeAlgorithms.lean) | Sections V–VI (`Alg_SMILP`, `Alg_SLPH`, `(28a)`–`(30b)`), Section VII | `abs_penalty_epigraph_iff`, `polyObjective_le_smilpPolyObj`, `smilpPolyObj_le_slphPolyObj`, `isSmilpRepaired_elec_of_isFeasible`, `isSmilpRepaired_moegf_of_isMoegfFeasible`, `isSmilpRepaired_nonstationary_sampleDispatch`, `smilpStepState_alpha_bounds`, `smilp_phaseII_exact_feasible`, `steeringPenalty_eq_zero_iff`, `slphStepPhase2_target_binary`, `slph_moegf_termination_of_steeringPenalty_eq_zero`, `optGap_nonneg_of_micp_lower_bound` |
