# A New Search Direction for Full-Newton Step Infeasible Interior-Point Method in Linear Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A new search direction for full-Newton step infeasible interior-point method in linear optimization*
- **Author(s)**: B. Kheirfam
- **Copyright**: Copyright © 2021 B. Kheirfam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.07223 (`arXiv:2102.07223v1`, published 2021-02-14); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a Lean 4 formalization of B. Kheirfam's preprint `arXiv:2102.07223v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.

Every mathematical definition, equation, lemma, algorithm recurrence, and theorem in Sections 2–4 of `main.tex` (lines 135–512) is formalized on canonical linear-programming and interior-point carriers (`Matrix m n ℝ`, `LinearProgramming.IsPrimalFeasible`, `LinearProgramming.IsStrictPrimalFeasible`, `LinearProgramming.IsPrimalOptimal`, `LinearProgramming.IsCentralPathPoint`, `Optimization.InteriorPoint.IsUnreducedNewtonStep`, and `Optimization.InteriorPoint.vecNorm`). Sections 1 and 5 of `main.tex` consist solely of literature background and concluding prose without mathematical statements.

Two compiled-source discrepancies in `arXiv:2102.07223v1` — an omitted proximity-neighborhood factor `(√n + 4τ)² = (√n + 1/3)²` (and integer ceiling rounding) in the main iteration bound of Theorem 5 (`main.tex:505–512`, refuted by `Papers.arxiv_2102_07223.exists_counterexample_paperIterBound`, `Papers.arxiv_2102_07223.exists_counterexample_paperIterBound_gt_one`, and `Papers.arxiv_2102_07223.algStopIter_gt_paperIterBound_fin4`, and sharply repaired in `Papers.arxiv_2102_07223.algState_isEpsSolution_of_ge_ceil`, `Papers.arxiv_2102_07223.algState_isEpsSolution_of_feasible`, and `Papers.arxiv_2102_07223.algStopIter_le_ceil`), and a loose intermediate bound `10 τ²` in place of the exact parallelogram combination `8 τ²` in the proof step preceding Lemma 4 (`main.tex:484–487`) for `4 ≤ n ≤ 7` (refuted at `n = 4` by `Papers.arxiv_2102_07223.one_twelfth_lt_paperYTau_four` and resolved for all `n ≥ 4` via `Papers.arxiv_2102_07223.refinedYTau_lt_one_twelfth` and `Papers.arxiv_2102_07223.fullNewtonIterate_preserves_nbhd`) — are documented in [Formalization Notes](#formalization-notes).

## Module Structure & Section Mapping

All declarations live in `namespace Papers.arxiv_2102_07223` across the six modules under [`Papers/arxiv_2102_07223/`](Papers/arxiv_2102_07223/):

| Source Section (`main.tex`) | Module | Mathematical Content & Key Declarations |
| :--- | :--- | :--- |
| Section 2 (`main.tex:135–210`) | [`Preliminaries.lean`](Papers/arxiv_2102_07223/Preliminaries.lean) | Standard-form dual slack feasibility and optimality (`IsDualSlackFeasible`, `IsStrictDualSlackFeasible`, `IsDualSlackOptimal`, `optimal_compSlack_eq_zero`), infinity-norm box bound `(1)` (`norm_pair_le_iff_box`), `ε`-solutions (`residualGapMax`, `IsEpsSolution`), perturbed family `(P_ν)` and `(D_ν)` (`initX`, `initY`, `initS`, `rB0`, `rC0`, `perturbedB`, `perturbedC`, `SatisfiesIPC`, `satisfiesIPC_perturbed_one`), Lemma 1 (`feasible_iff_forall_perturbed_satisfiesIPC`), perturbed central-path existence and uniqueness `(2)`–`(4)` (`existsUnique_isCentralPathPoint`, `existsUnique_perturbed_centralPath`, `isCentralPathPoint_iff_nonneg`, `existsUnique_perturbed_centralPath_nonneg`), and square-root equivalences `(5)`–`(8)` (`compSlack_eq_mu_iff_div_eq_sqrt_div`, `isCentralPathPoint_iff_div_eq_sqrt_div`). |
| Section 3 (lines 211–290) & Section 4.1 (lines 324–419) | [`SearchDirections.lean`](Papers/arxiv_2102_07223/SearchDirections.lean) | Darvay–Takács AET admissibility and strict monotonicity (`IsAdmissibleAET`, `IsAdmissibleAET.strictMonoOn`, `IsAdmissibleAET.apply_eq_sqrt_iff`, `isAdmissibleAET_sq`), scaling and centrality direction `p_v = (v - v³) / (2v² - e)` (`scaledV`, `scaledMatrix`, `aetPv`, `pvVec`), general and quadratic-AET unreduced and rescaled Newton systems `(12)`–`(20)` (`IsGeneralAETNewtonStep`, `IsGeneralScaledNewtonStep`, `isGeneralAETNewtonStep_iff_isGeneralScaledNewtonStep`, `existsUnique_isGeneralAETNewtonStep`, `existsUnique_isGeneralScaledNewtonStep`, `IsNewtonStep`, `IsScaledNewtonStep`, `isNewtonStep_iff_isScaledNewtonStep`, `isNewtonStep_iff_backTransformed_isScaledNewtonStep`, `hasDerivAt_aetCentering`, `existsUnique_isNewtonStep`, `existsUnique_isScaledNewtonStep`, `newtonStep`, `fullNewtonIterate`), proximity measure `δ(v)` and parallelogram identity `(21)`–`(23)` (`proximity`, `qvVec`, `omegaVal`, `proximity_sq_add_qvVec_sq_div_four`), full-Newton step strict feasibility Lemma 2 (`nextIterate_strictFeasible`), and post-step proximity bounds Lemma 3 (`proximity_next_le_eight`, `proximity_next_le`). |
| Section 4.2 (lines 421–453) | [`ScaledSubspaces.lean`](Papers/arxiv_2102_07223/ScaledSubspaces.lean) | Scaled null and row subspaces (`inScaledNullSpace`, `inScaledRowSpace`), unique orthogonal affine intersection `q` (`existsUnique_orthoMeetPoint`, `orthoMeetPoint`, `orthoMeetPoint_spec`, `orthoMeetPoint_unique`), energy identity `2 ω = ‖q‖² + ‖p_v - q‖²` (`two_mul_omegaVal_eq`, `two_mul_omegaVal_le`), Roos bounds `(28)`–`(30)` on rescaled step energy `ω` (`vecNorm_orthoMeetPoint_le_div_inf`), and proximity control on `‖e - v‖`, `‖v‖`, `min(v)`, and `‖q‖` (`vecNorm_one_sub_le_four_mul_proximity`, `vecNorm_le_sqrt_card_add_four_mul_proximity`, `one_sub_four_mul_proximity_le_apply`, `vecNorm_orthoMeetPoint_le`). |
| Section 3 (lines 217–221), Section 4.1 (lines 337–340) & Section 4.3 (lines 456–493) | [`OmegaBounds.lean`](Papers/arxiv_2102_07223/OmegaBounds.lean) | General AET perturbed central-path characterization `(9)`–`(11)` (`isCentralPathPoint_iff_generalAET`), combined perturbed strict feasibility for `fullNewtonIterate` Lemma 2 (`fullNewtonIterate_strictFeasible`), monotonicity of `qBoundFn` and `chiFn`, energy bound `omegaVal_le_fTau`, disproof of `y(1/12) ≤ 1/12` at `n = 4` for `paperYTau` (`one_twelfth_lt_paperYTau_four`) alongside validity for `n ≥ 8` (`paperYTau_le_one_twelfth_of_eight_le`), sharp parallelogram threshold `refinedYTau_lt_one_twelfth` for all `n ≥ 4`, and neighborhood invariance Lemma 4 (`fullNewtonIterate_preserves_nbhd`). |
| Section 3, Algorithm 1 (lines 291–321) & Section 4.4 (lines 505–512) | [`Algorithm.lean`](Papers/arxiv_2102_07223/Algorithm.lean) | Full-Newton step infeasible interior-point algorithm state and recurrence (`AlgState`, `initAlgState`, `algNextState`, `algNextState_eq_of_isScaledNewtonStep`, `algState`), geometric decay of `μ`, `ν`, and primal/dual equality residuals (`algState_mu`, `algState_nu`, `algNextState_primalResidual_eq`, `algNextState_dualResidual_eq`), unadjusted complexity expression `paperIterBound`, and concrete `m = 1, n = 4` counterexamples (`counterexample_paperIterBound_fin4`, `exists_counterexample_paperIterBound`, `counterexample_paperIterBound_fin4_gt_one`, `exists_counterexample_paperIterBound_gt_one`). |
| Section 4.4 (lines 495–512) | [`Complexity.lean`](Papers/arxiv_2102_07223/Complexity.lean) | Inductive well-definedness and neighborhood preservation across all iterations (`algState_invariant`), geometric residual and complementarity bounds (`algState_primalResidual_norm_eq`, `algState_dualResidual_norm_eq`, `algState_dotProduct_le`), sharp polynomial iteration complexity bounds Theorem 5 (`repairedIterBound`, `twoNIterBound`, `algState_isEpsSolution_of_ge_ceil`, `exists_algState_isEpsSolution_le_ceil`, `algState_isEpsSolution_of_ge_ceil_twoN`, `algState_isEpsSolution_of_feasible`), `while`-loop stopping-time bounds (`algStopIter`, `algStopIter_le_ceil`, `algStopIter_le_ceil_twoN`, `algState_algStopIter_isEpsSolution`, `algStopIter_gt_paperIterBound_fin4`), and a non-square `m = 2, n = 4` infeasible-start witness (`exists_infeasible_start_epsSolution_fin2_fin4`). |

## Detailed Source Correspondence

- **Equation (1)** (`main.tex:153–155`): `norm_pair_le_iff_box`.
- **Lemma 1** (`main.tex:175–179`, Ye's *Interior Point Algorithms*, Theorem 5.13): `feasible_iff_forall_perturbed_satisfiesIPC`.
- **Equations (2)–(4)** (`main.tex:183–189`): `existsUnique_isCentralPathPoint`, `existsUnique_perturbed_centralPath`, `isCentralPathPoint_iff_nonneg`, `existsUnique_perturbed_centralPath_nonneg`.
- **Equations (5)–(8)** (`main.tex:195–207`): `compSlack_eq_mu_iff_div_eq_one`, `compSlack_eq_mu_iff_sqrt_div_eq_one`, `compSlack_eq_mu_iff_div_eq_sqrt_div`, `isCentralPathPoint_iff_div_eq_sqrt_div`.
- **Equations (9)–(11)** (`main.tex:217–221`): `IsAdmissibleAET`, `IsAdmissibleAET.strictMonoOn`, `IsAdmissibleAET.apply_eq_sqrt_iff`, `isAdmissibleAET_sq`, `sq_eq_sq_sqrt_iff`, `isCentralPathPoint_iff_generalAET`.
- **Equations (12)–(20)** (`main.tex:239–271`): `scaledV`, `scaledMatrix`, `aetPv`, `pvVec`, `aetPv_sq_eq_pvVec`, `hasDerivAt_aetCentering`, `IsGeneralAETNewtonStep`, `IsGeneralScaledNewtonStep`, `isGeneralAETNewtonStep_iff_isGeneralScaledNewtonStep`, `existsUnique_isGeneralAETNewtonStep`, `existsUnique_isGeneralScaledNewtonStep`, `IsNewtonStep`, `IsScaledNewtonStep`, `isNewtonStep_iff_isScaledNewtonStep`, `isNewtonStep_iff_backTransformed_isScaledNewtonStep`, `existsUnique_isNewtonStep`, `existsUnique_isScaledNewtonStep`, `newtonStep`, `fullNewtonIterate`.
- **Equations (21)–(23)** (`main.tex:275–289`): `proximity`, `qvVec`, `omegaVal`, `dxScaled_eq_half_add`, `dsScaled_eq_half_sub`, `dxScaled_mul_dsScaled_eq`, `vecNorm_qvVec_sq_div_four_eq`, `proximity_sq_add_qvVec_sq_div_four`.
- **Algorithm 1** (`main.tex:302–321`): `AlgState`, `initAlgState`, `algNextState`, `algNextState_eq_of_isScaledNewtonStep`, `algState`, `algStopIter`.
- **Equations (24)–(25) & Lemma 2** (`main.tex:337–371`): `lineSearch_product_div_mu_eq`, `lineSearch_product_div_mu_ge`, `sq_add_mul_pvVec_sub_one_eq`, `sq_add_mul_pvVec_sub_one_nonneg`, `nextIterate_strictFeasible`, `nextIterate_primalResidual_eq`, `nextIterate_dualResidual_eq`, `fullNewtonIterate_strictFeasible`.
- **Equations (26)–(27) & Lemma 3** (`main.tex:377–419`): `sqrt_le_nextScaledV`, `inv_sqrt_two_lt_nextScaledV`, `vecNorm_one_sub_nextScaledV_sq_le`, `proximity_next_le_eight`, `proximity_next_le`.
- **Equations (28)–(30)** (`main.tex:432–452`): `existsUnique_orthoMeetPoint`, `orthoMeetPoint`, `two_mul_omegaVal_eq`, `two_mul_omegaVal_le`, `vecNorm_orthoMeetPoint_le_div_inf`, `vecNorm_one_sub_le_four_mul_proximity`, `vecNorm_le_sqrt_card_add_four_mul_proximity`, `one_sub_four_mul_proximity_le_apply`, `vecNorm_orthoMeetPoint_le`.
- **Equations (31)–(32) & Lemma 4** (`main.tex:460–493`): `qBoundFn_mono`, `omegaVal_le_fTau`, `chiFn_mono`, `tau_sq_add_fTau_lt_half`, `refinedYTau_lt_one_twelfth`, `fullNewtonIterate_preserves_nbhd`.
- **Theorem 5** (`main.tex:505–512`): `algState_invariant`, `algState_primalResidual_norm_eq`, `algState_dualResidual_norm_eq`, `algState_dotProduct_le`, `algState_isEpsSolution_of_ge_ceil`, `exists_algState_isEpsSolution_le_ceil`, `algState_isEpsSolution_of_ge_ceil_twoN`, `algState_isEpsSolution_of_feasible`, `algStopIter_le_ceil`, `algStopIter_le_ceil_twoN`, `algState_algStopIter_isEpsSolution` (with statement discrepancy documented in [Formalization Notes](#formalization-notes)).

## Formalization Notes

This document records two mathematical discrepancies encountered while formalizing B. Kheirfam, *"A new search direction for full-Newton step infeasible interior-point method in linear optimization"*, `arXiv:2102.07223v1` (2021-02-14), together with their compiling Lean 4 counterexamples and sharp repaired formulations in `namespace Papers.arxiv_2102_07223`.

---

### 1. Theorem 5 (`main.tex:505–512`, `arXiv:2102.07223v1`) — Off-Central-Path Duality-Gap Factor and Integer Rounding in the Iteration Bound

### Source location and statement

In Section 4.4 (`main.tex`, lines 500–512 of `arXiv:2102.07223v1`), Theorem 5 (numbered sequentially after Lemmas 1–4) states that if `(P)` and `(D)` are feasible and `‖(x*; s*)‖_∞ ≤ ξ` for `ξ > 0` and primal–dual optimal solutions `x*` and `(y*, s*)`, then Algorithm 1 finds an `ε`-optimal solution in at most

$$22 n \log \frac{\max\{n \xi^2, \|r_b^0\|, \|r_c^0\|\}}{\varepsilon}$$

main iterations.

### Mathematical analysis of the discrepancy

At main iteration `k`, the barrier parameter satisfies `μ_k = (1 - θ)^k ξ²`, while the iterate `(x^k, y^k, s^k)` lies in the `τ`-neighborhood `δ(v^k) ≤ τ = 1 / 12` rather than on the exact central path `v^k = e`. Because `‖v^k‖ ≤ √n + 4 δ(v^k) ≤ √n + 4 τ = √n + 1 / 3` (`main.tex:445`), the complementarity inner product satisfies

$$(x^k)^T s^k = \mu_k \|v^k\|^2 \leq (1 - \theta)^k (\sqrt{n} + 1/3)^2 \xi^2$$

rather than `(1 - θ)^k n ξ²` (`algState_dotProduct_le`). In addition, when the initial point `(x^0, y^0, s^0) = ξ(e, 0, e)` already satisfies `r_b^0 = 0`, `r_c^0 = 0`, and `v^0 = e`, the first loop body of Algorithm 1 (`main.tex:311–318`) solves the rescaled Newton system with zero right-hand sides (`p_{v^0} = 0`, `r_b^0 = 0`, `r_c^0 = 0`), takes `(Δx, Δy, Δs) = (0, 0, 0)`, and updates `μ` and `ν` only at the end of the iteration, so `(x^1)^T s^1 = (x^0)^T s^0 = n ξ²` while the unadjusted real bound `22 n log(max{n ξ², ‖r_b^0‖, ‖r_c^0‖} / ε)` can lie strictly in `(0, 1)`.

### Compiling counterexamples on canonical carriers

In [`Algorithm.lean`](Papers/arxiv_2102_07223/Algorithm.lean) and [`Complexity.lean`](Papers/arxiv_2102_07223/Complexity.lean), we provide two concrete `m = 1, n = 4` full-row-rank linear program counterexamples (`A = [1, 1, 1, 1]`, `b = [4]`, `c = [1, 1, 1, 1]^T`, primal optimal `x* = e`, dual optimal `(y*, s*) = ([1], 0)`, box bound `ξ = 1` so `‖(x*, s*)‖_∞ = 1 ≤ ξ`, and step parameter `θ = 1 / (22 · 4) = 1 / 88`), covering both the sub-unit and multi-iteration regimes:

1. **Sub-unit regime (`counterexample_paperIterBound_fin4`, `exists_counterexample_paperIterBound`)**: with `ε = 99 / 25 = 3.96 > 0`, every standing and local hypothesis holds, `r_b^0 = 0`, `r_c^0 = 0`, and `paperIterBound A b c ξ ε = 88 log(100 / 99) ∈ (0, 1)` (`⌊paperIterBound⌋₊ = 0`, `⌈paperIterBound⌉₊ = 1`), yet at both `k = 0` and `k = 1`, `(x^k)^T s^k = 4 > ε` and `¬ IsEpsSolution A b c ε x^k y^k s^k`.
2. **Multi-step regime (`counterexample_paperIterBound_fin4_gt_one`, `exists_counterexample_paperIterBound_gt_one`, `algStopIter_gt_paperIterBound_fin4`)**: with `ε = 7909 / 2000 = 3.9545 > 0`, we have `1 < paperIterBound A b c ξ ε = 88 log(8000 / 7909) < 2` (`⌊paperIterBound⌋₊ = 1 ≥ 1`, `⌈paperIterBound⌉₊ = 2`), and even after a nonzero Newton step at iteration `2` (`Δx^1 = 0`, `Δy^1 = [1/89]`, `Δs^1 = -(1/89)e`, giving `x^2 = e`, `s^2 = (88/89)e`, and `(x^2)^T s^2 = 352 / 89 = 3.955056... > ε`), every iterate `k ≤ 2` violates `IsEpsSolution A b c ε`, so the `while`-loop stopping iteration `algStopIter` satisfies `⌈paperIterBound⌉₊ = 2 < algStopIter`.

### Sharp repaired formulation

Replacing `n ξ²` inside `max{...}` by the proximity-neighborhood bound `(√n + 1/3)² ξ²` (`repairedIterBound`) — or by `2 n ξ²` (`twoNIterBound`, since `(√n + 1/3)² ≤ (49/36) n ≤ 2 n` for all `n ≥ 4`, proved in `sq_sqrt_add_one_third_le` and `sq_sqrt_add_one_third_le_two_mul`) — and rounding up via `Nat.ceil` preserves the `O(n log(... / ε))` polynomial complexity of Theorem 5:

- `algState_isEpsSolution_of_ge_ceil`, `exists_algState_isEpsSolution_le_ceil`, and `algState_isEpsSolution_of_feasible` ([`Complexity.lean`](Papers/arxiv_2102_07223/Complexity.lean)): for every `k ≥ ⌈22 n log(max{(√n + 1/3)² ξ², ‖r_b^0‖, ‖r_c^0‖} / ε)⌉₊`, iterate `k` of Algorithm 1 satisfies `x^k > 0`, `s^k > 0`, and `IsEpsSolution A b c ε x^k y^k s^k`.
- `algState_isEpsSolution_of_ge_ceil_twoN` ([`Complexity.lean`](Papers/arxiv_2102_07223/Complexity.lean)): the same conclusion holds for every `k ≥ ⌈22 n log(max{2 n ξ², ‖r_b^0‖, ‖r_c^0‖} / ε)⌉₊`.
- `algStopIter_le_ceil`, `algStopIter_le_ceil_twoN`, and `algState_algStopIter_isEpsSolution` ([`Complexity.lean`](Papers/arxiv_2102_07223/Complexity.lean)): the `while`-loop stopping time `algStopIter` of Algorithm 1 is bounded above by both `⌈repairedIterBound A b c ξ ε⌉₊` and `⌈twoNIterBound A b c ξ ε⌉₊`, and its terminal iterate is strictly positive and an `ε`-solution.

---

### 2. Section 4.3 (`main.tex:484–487`, `arXiv:2102.07223v1`) — Intermediate Numerical Estimate `y(τ) < 1 / 12` Preceding Lemma 4

### Source location and statement

In Section 4.3 (`main.tex`, lines 484–487 of `arXiv:2102.07223v1`), to deduce Lemma 4 (if `τ = 1 / 12`, `θ = 1 / (22 n)`, and `n ≥ 4`, then `δ(v) ≤ τ` implies `δ(v_+) ≤ τ`) from Lemma 3, the proof defines

$$y(\tau) := \frac{\chi(\tau^2 + f(\tau))\big(\theta \sqrt{n} + 10\tau^2 + f(\tau)\big)}{2\sqrt{1 - \theta}}$$

and asserts that for `τ = 1 / 12`, `θ = 1 / (22 n)`, and `n ≥ 4`, one has `y(τ) ≤ 0.0827 < 1 / 12`.

### Mathematical analysis of the proof-step discrepancy

At `n = 4`, `θ = 1 / 88`, and `τ = 1 / 12`, exact rational arithmetic gives `qBoundFn = 85 / 528` and `f(1 / 12) = 18577 / 278784 ≈ 0.066636` (so `(1/12)² + f(1/12) = 20513 / 278784 ≈ 0.07358 < (1 - θ) / 2`), for which `y(1 / 12) ≈ 0.08894 > 1 / 12 ≈ 0.08333`; similarly `y(1 / 12) > 1 / 12` for `n ∈ {4, 5, 6, 7}`, whereas `y(1 / 12) ≤ 1 / 12` holds for all `n ≥ 8` (and approaches `≈ 0.06893 < 1 / 12` as `n → ∞`).

The extra `2 δ(v)²` in `10 δ(v)² + ω` originates in the last two lines of the proof of Lemma 3 (`main.tex:414–415`), where `9 ‖p_v‖² / 4 + ‖q_v‖² / 4` is bounded via `‖q_v‖² / 4 ≤ δ(v)² + ω` (`main.tex:363`) instead of the exact parallelogram identity

$$\frac{\|p_v\|^2}{4} + \frac{\|q_v\|^2}{4} = \frac{\|d_x + d_s\|^2 + \|d_x - d_s\|^2}{4} = \frac{\|d_x\|^2 + \|d_s\|^2}{2} = \omega,$$

which immediately gives `9 ‖p_v‖² / 4 + ‖q_v‖² / 4 = 8 δ(v)² + ω`. Note that Lemma 3 itself remains true as stated (both the tighter `8 δ(v)² + ω` bound `proximity_next_le_eight` and the verbatim `10 δ(v)² + ω` bound `proximity_next_le` are proved in [`SearchDirections.lean`](Papers/arxiv_2102_07223/SearchDirections.lean)), and Lemma 4 itself holds as stated for all `n ≥ 4` once `8 δ(v)² + ω` is used.

### Compiling counterexample and sharp resolution

In [`OmegaBounds.lean`](Papers/arxiv_2102_07223/OmegaBounds.lean):

- `one_twelfth_lt_paperYTau_four` proves `(1 / 12 : ℝ) < paperYTau 4 (1 / (22 * 4)) (1 / 12)` at `n = 4`, refuting the intermediate inequality `y(1 / 12) ≤ 1 / 12` for `paperYTau`.
- `paperYTau_le_one_twelfth_of_eight_le` proves that `paperYTau n (1 / (22 * n)) (1 / 12) ≤ 1 / 12` holds for all `n ≥ 8`.
- `refinedYTau_lt_one_twelfth` proves that the parallelogram-refined upper bound `refinedYTau n (1 / (22 * n)) (1 / 12)` (with `8 τ²` in place of `10 τ²`) is strictly less than `1 / 12` for every `n ≥ 4` (`≈ 0.08116 < 0.08333` at `n = 4`), and `fullNewtonIterate_preserves_nbhd` proves Lemma 4 faithfully for all `n ≥ 4`.
