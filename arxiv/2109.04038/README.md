# A Series Acceleration Algorithm for the Gamma–Pareto (Type I) Convolution and Related Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carl A. Wesolowski, Jane Alcorn, and Geoffrey T. Tucker, *A series acceleration algorithm for the gamma-Pareto (type I) convolution and related functions of interest for pharmacokinetics* (`arXiv:2109.04038v2`, DOI `10.1007/s10928-021-09779-4`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This file documents mathematical statement discrepancies identified while formalizing Carl A. Wesolowski, Jane Alcorn, and Geoffrey T. Tucker, *A series acceleration algorithm for the gamma-Pareto (type I) convolution and related functions of interest for pharmacokinetics* (`arXiv:2109.04038v2`, `New_GPC_algorithm_accepted_pdflatex.tex`). Each item includes both a compiling counterexample under the paper's standing parameter hypotheses (`0 < a`, `0 < b`, `0 < α` with `α ∉ ℕ`, `0 < β < t`) and the amended theorem proved under standard Lean axioms.

### 1. Positive-Integer Shape Parameters `a ∈ ℕ_{≥ 1}` in the Long-Time Series

- **Source location**: Theorem `` (``), intermediate steps ``–``, cumulative distribution ``, the long-time super-cumulative distribution and derivative equations in Subsection *Other long-$t$ functions; the integrals and derivative*, and Appendix `gpcsetup` (``, lines 682–686).
- **Note**: Writing the `k`-th long-time summand with unregularized rising factorials and Kummer functions, such as `(1 - a)_k * ₁F₁(a, a - k; -b t)` for `GPC` (and the shifted variants `(-a)_k * ₁F₁(a, a - k + 1; -b t)` for `GPC_F`, `(-a)_k / (a - k + 1) * ₁F₁(a, a - k + 2; -b t)` for `GPC_ℱ`, and `(1 - a)_k * (b t * ₁F₁(a, a - k; -b t) - (a - k - 1) * ₁F₁(a - 1, a - k - 1; -b t))` for `GPC'`), encounters nonpositive integer lower-parameter poles of `₁F₁` alongside vanishing Pochhammer prefactors when `a ∈ ℕ_{≥ 1}`. In particular, at `a = 1` (exponential–Pareto convolution), `(1 - 1)_k = 0` for all `k ≥ 1` and `(-1)_k = 0` for all `k ≥ 2`, annihilating the infinite series (and terminating `gpcsetup`'s `Hypergeometric1F1`/`Pochhammer` loop prematurely) for any real values assigned to the pole-indexed `₁F₁` terms.
- **Counterexamples**:
  - `pochhammer_inner_tsum_one_ne_mul` (`Papers/arxiv_2109_04038/Convergence.lean`)
  - `gammaParetoConv_one_ne_unregularized_longSeries` (`Papers/arxiv_2109_04038/LongTime.lean`)
  - `gammaParetoCDF_one_ne_unregularized_longSeries` (`Papers/arxiv_2109_04038/LongTimeCDF.lean`)
  - `gammaParetoSuperCDF_one_ne_unregularized_longSeries` (`Papers/arxiv_2109_04038/LongTimeSuperCDF.lean`)
  - `deriv_gammaParetoConv_one_ne_unregularized_longSeries` (`Papers/arxiv_2109_04038/LongTimeDerivative.lean`)
- **Amended statements**: Formulating the summands with `Real.regularizedKummerM` (`₁F̃₁`) cancels the Gamma poles against `(1 - a)_k / Γ(a)` and holds unconditionally for all `0 < a` (`gammaParetoConv_eq_longSeries_regularized`, `gammaParetoCDF_eq_longSeries_regularized`, `gammaParetoSuperCDF_eq_longSeries_regularized`, `deriv_gammaParetoConv_eq_longSeries_regularized`, `gpcLongAlgReg`), while the literal `Real.kummerM` series and `gpcLongAlg` hold whenever `∀ m : ℕ, a ≠ m + 1` (`gammaParetoConv_eq_longSeries`, `gammaParetoCDF_eq_longSeries`, `gammaParetoSuperCDF_eq_longSeries`, `deriv_gammaParetoConv_eq_longSeries`, `gpcLongAlg_eq_gpcLongAlgReg`).

### 2. Unit Shape Parameter `a = 1` in the Unscaled Short-Time Derivative Series

- **Source location**: Equation `` in Subsection *The Gamma-Pareto type I convolution and related functions*.
- **Note**: In `\sum_{n=0}^{\infty} \frac{(a + n - 1)(-b t)^n}{n!} B_{1 - \beta / t}(a + n - 1, -\alpha)`, the `n = 0` summand contains `(a - 1) B_{1 - \beta / t}(a - 1, -\alpha)`, which has a removable `0 × ∞` singularity at `a = 1` with analytic limit `1`. Evaluating the unscaled product `(1 + n - 1) * B0` in `ℝ` forces the `n = 0` term to vanish for every `B0 : ℝ`, omitting the positive boundary term `b * α * β ^ α * t ^ (-α - 1)`.
- **Counterexample**: `deriv_gammaParetoConv_one_ne_unregularized_shortSeries` (`Papers/arxiv_2109_04038/ShortTime.lean`).
- **Amended statements**: Replacing `(a + n - 1) * B_z(a + n - 1, -α)` by `Real.scaledIncompleteBeta (a + n - 1) (-α) z` holds for all `0 < a` (`deriv_gammaParetoConv_eq_shortSeries_scaled`), yields `deriv (gammaParetoConv 1 b α β) t = -b * gammaParetoConv 1 b α β t + b * α * β ^ α * t ^ (-α - 1)` at `a = 1` (`deriv_gammaParetoConv_one`), and recovers `` whenever `a ≠ 1` (`deriv_gammaParetoConv_eq_shortSeries`).

### 3. Asymptotic Consecutive-Term Ratio in the Long-Time Series

- **Source location**: Appendix Subsection *Long-$t$ GPC algorithm convergence rapidity* (``) and Subsection *Choosing when to use the short-$t$ and long-$t$ algorithms* (``).
- **Note**: The displayed ratio of the `(k + 1)`-st to `k`-th long-time summand omits the rising-factorial quotient `(1 - a)_{k + 1} / (1 - a)_k = k + 1 - a`, leading to the stated asymptotic `β / (k * t)` decay to `0` (`1 / (4 * k)` at `t = 4 * β`). Retaining `(1 - a)_k` cancels the `(k + 1)` factor from `(k + 1)! / k!`, so for `a ∉ ℤ` and `α ∉ ℕ` the ratio converges to `β / t` (`1 / 4` at `t = 4 * β`).
- **Counterexamples**: `not_tendsto_gpcLongTerm_ratio_zero` and `not_tendsto_gpcLongTerm_ratio_div_inv_k` at `(a, b, α, β, t) = (1 / 2, 1, 1 / 4, 1, 4)` (`Papers/arxiv_2109_04038/Convergence.lean`).
- **Amended statements**: `tendsto_gpcLongTerm_ratio` (limit `β / t`) and `tendsto_gpcLongTerm_ratio_four_mul` (limit `1 / 4` at `t = 4 * β`) in `Papers/arxiv_2109_04038/Convergence.lean`.

### 4. Parameter Regimes for Long-Time Summand Signs and Strict Magnitude Monotonicity

- **Source location**: Discussion immediately following Theorem `` (`New_GPC_algorithm_accepted_pdflatex.tex:409`, Subsection *GPC type I secondary definition: The long-$t$ algorithm*).
- **Note**: The prose states unconditionally that every Eq. `\eqref{eq:accelgpc}` term `v_k` (`k ≥ 1`) is negative when `k > α`, initially positive when `1 ≤ k < α`, and strictly decreasing in magnitude (`|v_{k + 1}| < |v_k|`) *"in any case"*. All three claims fail without sharp parameter conditions:
  - **Unit shape `a = 1`**: `(1 - 1)_k = 0` annihilates `gpcLongTerm 1 b α β t k` for all `k ≥ 1`, giving a counterexample to strict sign and strict magnitude decrease.
  - **Large shape `a > 1`**: even with `β / t + b * β = 5 / 16 ≤ 1`, the `(1 - a)_j` finite Pochhammer sum can change sign, yielding a positive `k = 1 > α` summand at `(3 / 2, 1 / 16, 1 / 4, 1, 4)` and a negative `k = 1 < α` summand at `(3 / 2, 1 / 16, 3 / 2, 1, 4)`.
  - **Strict magnitude decrease**: requires all three of `0 < a ≤ 1` (`0 < a < 1` for unregularized `gpcLongTerm`), `0 < α < 1`, and `β / t + b * β ≤ 1`. Violating any single condition breaks `|v_2| < |v_1|` even at `t = 4 * β`.
- **Counterexamples** (`Papers/arxiv_2109_04038/Convergence.lean`):
  - `gpcLongTerm_one_eq_zero`, `not_abs_gpcLongTerm_one_succ_lt` (`a = 1`, all `k ≥ 1`).
  - `gpcLongTerm_pos_counterexample_of_gt_one`, `gpcLongTermReg_pos_counterexample_of_gt_one` (`(3 / 2, 1 / 16, 1 / 4, 1, 4, 1)`).
  - `gpcLongTerm_neg_counterexample_of_gt_one`, `gpcLongTermReg_neg_counterexample_of_gt_one` (`(3 / 2, 1 / 16, 3 / 2, 1, 4, 1)`).
  - `abs_gpcLongTerm_one_lt_two_counterexample` (`(1 / 2, 6, 1 / 4, 1, 4)` violating `β / t + b * β ≤ 1`).
  - `abs_gpcLongTerm_one_lt_two_of_a_gt_one_counterexample`, `abs_gpcLongTermReg_one_lt_two_of_a_gt_one_counterexample` (`(3 / 2, 1 / 8, 1 / 4, 1, 4)` with `0 < α < 1` and `β / t + b * β = 3 / 8 ≤ 1`).
  - `abs_gpcLongTerm_one_lt_two_of_alpha_gt_one_counterexample`, `abs_gpcLongTermReg_one_lt_two_of_alpha_gt_one_counterexample` (`(1 / 2, 1 / 100, 19 / 10, 1, 4)` with `0 < a < 1` and `β / t + b * β = 26 / 100 ≤ 1`).
- **Amended statements** (`Papers/arxiv_2109_04038/Convergence.lean`): `gpcLongTermReg_neg_of_le_one` (`gpcLongTerm_neg_of_lt_one`) for `k > α`, `gpcLongTermReg_pos_of_le_one` (`gpcLongTerm_pos_of_lt_one`) for `1 ≤ k < α`, geometric bound `abs_gpcLongTermReg_succ_lt_mul`, and `abs_gpcLongTermReg_succ_lt_of_add_le_one` (`abs_gpcLongTerm_succ_lt_of_add_le_one`) on `0 < a ≤ 1` (`0 < a < 1`), `0 < α < 1`, `β / t + b * β ≤ 1`.

### 5. Long-Time Super-CDF (`GPC_ℱ`) Summand Signs

- **Source location**: Paragraph immediately following the long-time super-CDF equation (`New_GPC_algorithm_accepted_pdflatex.tex:443`, Subsection *Other long-$t$ functions; the integrals and derivative*).
- **Note**: The text asserts that every `k ≥ 2` summation element of `GPC_ℱ` is negative when `k > α`, *"and a multiplied out positive first term when `α < 2`"*. Both statements fail under `a > 0, b > 0, α > 0, β > 0, t > 0`:
  - At `k = 2`, `(-1)^2 / (2! * (2 - α)) > 0` for `0 < α < 2` and `₁F̃₁(a, a; -b * t) = e^{-bt} / Γ(a) > 0`, so the leading `-α * b^a * t^{a + 1}` prefactor makes the multiplied-out `k = 2` summand strictly negative for every `0 < α < 2` (and positive only for `2 < α`).
  - For `k ≥ 2`, strict negativity on `k > α` and positivity on `2 ≤ k < α` hold under `0 < a ≤ 1` (`0 < a < 1` unregularized), whereas `a = 1` annihilates `gpcSuperCDFLongTerm` and `a > 1` admits positive `k > α` terms.
- **Counterexamples** (`Papers/arxiv_2109_04038/LongTimeSuperCDF.lean`):
  - `gpcSuperCDFLongTermReg_two_neg_of_lt_two`, `gpcSuperCDFLongTerm_two_neg_of_lt_two`, and concrete witness `gpcSuperCDFLongTerm_two_neg_counterexample` at `(1 / 2, 1, 1 / 4, 1, 4, 2)`.
  - `gpcSuperCDFLongTerm_one_eq_zero` (`a = 1`, all `k ≥ 2`).
  - `gpcSuperCDFLongTerm_pos_counterexample_of_gt_one`, `gpcSuperCDFLongTermReg_pos_counterexample_of_gt_one` at `(5 / 2, 1 / 16, 1 / 4, 1, 4, 3)` (`k = 3 > 1 / 4 = α`).
- **Amended statements** (`Papers/arxiv_2109_04038/LongTimeSuperCDF.lean`): `gpcSuperCDFLongTermReg_two_pos_of_gt_two` (`gpcSuperCDFLongTerm_two_pos_of_gt_two`) for `k = 2, 2 < α`, and `gpcSuperCDFLongTermReg_neg_of_le_one`, `gpcSuperCDFLongTerm_neg_of_lt_one`, `gpcSuperCDFLongTermReg_pos_of_le_one`, `gpcSuperCDFLongTerm_pos_of_lt_one` for `0 < a ≤ 1` (`0 < a < 1`).

### 6. Appendix Mathematica Source Code: Spurious `-conscale` Sign and Signed `Ordering`

- **Source location**: Precision-selection code note (`New_GPC_algorithm_accepted_pdflatex.tex:495`), Appendix Subsection *Mathematica source code of the GPC type I accelerated algorithm* (``, lines 669, 671, 694–700), and Figure `Fig-3.png` panel `a`.
- **Statement discrepancies**:
  1. **Spurious minus sign `-conscale` in `gpcshort` (`line 669`)**: Line 669 assigns `storage = -conscale * First@Last@Reap@While[...]`, whereas `conscale > 0` already has the positive sign of Eq. (5)/(9), line 672 (`outmax = conscale ...`), and Fig. 3a (where the `n = 0` term is positive). Because every finite alternating partial sum of the true `gpcShortStorage` is strictly positive whenever `b * (t - β) ≤ 1`, the literal `gpcslow` and `gpc` (`β < t < 4 * β`) return `-GPC(t) < 0` for every tolerance `tol`.
  2. **Signed `Ordering[storage, -1][[1]] - 1` (`lines 495, 671`)**: Unlike `gpcsetup` (`Ordering[Abs[storage], -1][[1]]` on line 684), `gpcshort` applies `Ordering[storage, -1]` without `Abs`, selecting the signed maximum rather than the maximum-magnitude index. For literal `-conscale`, index `0` maximizes `|storage|` under `b * (t - β) ≤ 1` yet is strictly negative (`storage 0 < 0 < storage 1`, e.g., Dog 1 at `t = 4 * β`). Even after fixing `-conscale` to `+conscale`, odd-index magnitude peaks fail `IsValueArgmax` (e.g., at `(1, 2, 1 / 2, 1, 2)`, index `1` strictly maximizes `|storage|` while `storage 1 < 0 < storage 0`).
- **Counterexamples** (`Papers/arxiv_2109_04038/Algorithm.lean`):
  - `gpcSlowBuggy_lt_zero`, `gpcSlowBuggy_ne_gammaParetoConv`, `gpcAlgBuggy_lt_zero`, `gpcAlgBuggy_ne_gammaParetoConv`, `gpcAlgBuggy_dog1_lt_zero`, `gpcAlgBuggy_dog1_ne_gammaParetoConv`.
  - `isAbsArgmax_gpcShortStorageBuggy_zero`, `not_isValueArgmax_gpcShortStorageBuggy_zero`, `not_isValueArgmax_gpcShortStorageBuggy_dog1_zero`, `isAbsArgmax_gpcShortStorage_one`, `not_isValueArgmax_gpcShortStorage_one`.
- **Amended statements** (`Papers/arxiv_2109_04038/Algorithm.lean`): `gpcSlowRepaired` (`+conscale`), `gpcAlgRepaired`, and truncation error bounds `abs_gpcSlowRepaired_sub_gammaParetoConv_le`, `abs_gpcSlowRepaired_sub_gammaParetoConv_le_tol`, `abs_gpcLongAlgReg_sub_gammaParetoConv_le`, and `abs_gpcAlgRepaired_sub_gammaParetoConv_le_max_tol`.

## Source & Attribution

- **Title**: *A series acceleration algorithm for the gamma-Pareto (type I) convolution and related functions of interest for pharmacokinetics*
- **Author(s)**: Carl A. Wesolowski, Jane Alcorn, Geoffrey T. Tucker
- **Copyright**: Copyright © 2021 Carl A. Wesolowski, Jane Alcorn, Geoffrey T. Tucker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.04038 (`arXiv:2109.04038v2`); DOI: https://doi.org/10.1007/s10928-021-09779-4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, series representations, convergence theorems, Fubini double-series acceleration identities, combined short- and long-time evaluation formulas, finite-truncation algorithm specifications, and boundary parameter analyses in `New_GPC_algorithm_accepted_pdflatex.tex`, proved under standard Lean axioms:

- **Distributions and pharmacokinetic functionals**: Bateman–Gehlen exponential–exponential convolution (`EDC`), Pareto type I, Pareto type II, and Lomax densities (together with a Pareto II / Lomax bridge to `ProbabilityTheory.paretoTypeIIPDFReal`), the gamma–Pareto type I convolution density `gammaParetoConv` (`GPC`), its cumulative distribution `gammaParetoCDF` (`GPC_F`), its super-cumulative double integral `gammaParetoSuperCDF` (`GPC_ℱ`), the Pareto power-law tail asymptotic `GPC(t) / PD(t; α, β) → 1`, instantaneous disposition half-life, single-dose retained drug mass, and Gurland–Tripathi small-sample standard-deviation correction factor `c_n`.
- **Short-time incomplete-Beta series**: absolute and alternating convergence, consecutive-term ratio bound `b (t - β) / (n + 1)`, exponential majorant `exp (b (t - β))` (and `exp (3 b β)` at `t = 4 β`), alternating remainder truncation bounds, and series expansions for `GPC`, `GPC_F`, `GPC_ℱ`, and `GPC'`.
- **Long-time Kummer `₁F̃₁` / `₁F₁` series acceleration**: Euler cosecant reflection and meromorphic incomplete-Beta identities, Fubini double-series reorganization, long-time accelerated series for `GPC`, `GPC_F`, `GPC_ℱ`, and `GPC'`, consecutive-term ratio asymptotics, term-sign and magnitude monotonicity regimes (with boundary counterexamples), combined evaluation at the cutoff `t = 4 β`, and intended-domain verification for Dog 1 intravenous metformin disposition (`a = 0.3493`, `b = 0.7318`, `α = 0.2644`, `β = 25 / 3600`).
- **Finite-truncation algorithm and formalization notes**: formalization of the Appendix Mathematica routines (`gpcshort`, `gpcsetup`, `gpcslow`, `gpclong`, `gpc`) and `Ordering` peak-index selection, global `≤ tol` truncation error bounds for the repaired algorithm, and standard-Lean-axioms counterexamples/repairs for parameter-domain discrepancies and Appendix source-code bugs (see `## Formalization Notes`).
- **Scope boundary**: numerical regression runs, Nelder–Mead optimization timings, bootstrap simulations, experimental plot data, and arbitrary-precision decimal arithmetic heuristics (`$MinPrecision` / `$MaxExtraPrecision`) are computational benchmarks/runtime implementation details rather than mathematical theorems and are not part of the formalization. At positive-integer shape parameters `a ∈ ℕ_{≥ 1}`, the long-time series and short-time derivative are formalized across every positive shape parameter `a > 0` via regularized hypergeometric and incomplete-Beta functions alongside exact equivalence to the unregularized formulas off the integer poles (see `## Formalization Notes`).

## Module Map

- `Papers/arxiv_2109_04038.lean`: top-level import entry point for `Papers.arxiv_2109_04038`.
- `Papers/arxiv_2109_04038/Defs.lean`: unit step function, Bateman–Gehlen exponential–exponential convolution, Pareto types I/II and Lomax densities, `gammaParetoConv`, `gammaParetoCDF`, `gammaParetoSuperCDF`, tail asymptotics, disposition half-life, retained drug mass, and small-sample standard-deviation correction factor.
- `Papers/arxiv_2109_04038/Convergence.lean`: short-time series convergence and exponential majorants, Euler cosecant reflection and meromorphic incomplete-Beta identities, regularized long-time summand continuation, consecutive-term ratio limits, term-sign conditions, magnitude monotonicity theorems, and necessity counterexamples.
- `Papers/arxiv_2109_04038/ShortTime.lean`: short-time Maclaurin–incomplete-Beta series expansions for `gammaParetoConv`, `gammaParetoCDF`, `gammaParetoSuperCDF`, and `deriv (gammaParetoConv a b α β)`.
- `Papers/arxiv_2109_04038/LongTime.lean`: double-series Fubini acceleration for `gammaParetoConv`, combined short- and long-time evaluation at cutoff `4 * β`, and Dog 1 metformin intended-domain verification.
- `Papers/arxiv_2109_04038/LongTimeCDF.lean`: long-time accelerated series expansion for `gammaParetoCDF` (`GPC_F`).
- `Papers/arxiv_2109_04038/LongTimeSuperCDF.lean`: long-time accelerated series expansion, summand-sign characterization, and `k = 2` / `a ≥ 1` formalization notes disproofs for `gammaParetoSuperCDF` (`GPC_ℱ`).
- `Papers/arxiv_2109_04038/LongTimeDerivative.lean`: long-time accelerated series expansion for `deriv (gammaParetoConv a b α β)` (`GPC'`) and combined short- and long-time evaluation routines for `GPC_F`, `GPC_ℱ`, and `GPC'`.
- `Papers/arxiv_2109_04038/Algorithm.lean`: finite-truncation Mathematica routines (`gpcshort`, `gpcsetup`, `gpcslow`, `gpclong`, `gpc`), truncation error bounds, standard-Lean-axioms disproofs of the `-conscale` sign flip and signed `Ordering` defect, and the Pareto Type II / Lomax bridge to `ProbabilityTheory.paretoTypeIIPDFReal`.
- Supporting library modules:
  - `PaperLib.Analysis.SpecialFunctions.IncompleteBeta.Meromorphic`: meromorphic incomplete-Beta function `Real.meromorphicIncompleteBeta`, scaled companion `Real.scaledIncompleteBeta`, recurrences, derivatives, and reflection identities.
  - `PaperLib.Analysis.SpecialFunctions.IncompleteBeta.RegularizedKummer`: real regularized Kummer function `Real.regularizedKummerM`, contiguous relations, derivatives, Pochhammer generating series, and uniform decay bounds.
