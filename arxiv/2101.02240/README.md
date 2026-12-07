# Formalization of *The Problem with Grover-Rudolph State Preparation for Quantum Monte-Carlo*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Steven Herbert, *The Problem with Grover-Rudolph State
Preparation for Quantum Monte-Carlo* (`arXiv:2101.02240`).

## Source & Attribution

- **Title**: *The Problem with Grover-Rudolph State Preparation for Quantum Monte-Carlo*
- **Author(s)**: Steven Herbert
- **Copyright**: Copyright © 2021 Steven Herbert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.02240 (`arXiv:2101.02240`); DOI: https://doi.org/10.1103/PhysRevE.103.063302
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Structure

All declarations live in `namespace Papers.arxiv_2101_02240`, exported by
`Papers/arxiv_2101_02240.lean`, and build directly on canonical carriers from `Mathlib`, `TauCeti`,
and `CslibFrontier` (`Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.measure`,
`Cslib.Quantum.unitaryEquiv`, `Cslib.BitString.equivFin`, `TauCeti.LogConcave`,
`ProbabilityTheory.binomial`, `TauCeti.Probability.variance_of_hasLaw_binomial`,
`TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli`, `MeasureTheory.condExp`,
`ProbabilityTheory.variance`, `intervalIntegral`, and `Asymptotics.IsBigO`).

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2101_02240/GroverRudolph.lean` | §2 Preliminaries & §3 state-error setup (`\label{eqn30}`, `\label{eqn110}`–`\label{eqn130}`, Fig. `\label{f1}`, `\label{neweqn10}`–`\label{neweqn30}`) | `DiscreteDist`, `DiscreteDist.ofDensity`, `amplitudeState`, `controlledRyUnitary`, `groverRudolphStep`, `groverRudolphPrepare_exact`, `groverRudolphPrepare_firstStepError`, `DiscreteDist.one_le_meanGap`, `DiscreteDist.erroneousMean_eq`, `uniformDensity01_logConcave`, `truncatedExpDensity01_logConcave` |
| `Papers/arxiv_2101_02240/MainResult.lean` | §3 Main Result (Theorem at `main.tex:213-215`, `\label{eqn155}`–`\label{eqn160}`) | `mse`, `rmse`, `mse_decomp_of_condExp_zero`, `binomial_err_secondMoment`, `bernoulli_samples_proportion_secondMoment`, `main_theorem_mse_exact`, `main_theorem_sample_lower_bound`, `main_theorem_omega`, `main_theorem_softOmega`, `main_theorem_polylog_overhead`, `main_theorem_nonvacuous_logConcave` |
| `Papers/arxiv_2101_02240/Appendix.lean` | Appendix A (`\label{app}`, `\label{eqn50}`–`\label{eqn81}`, `\label{eqn200}`–`\label{eqn203}`) | `gridPoint`, `discretizedMeanRiemann`, `discretizedMeanCell`, `discretization_error_cell_le`, `discretization_error_riemann_le`, `sampling_error_mean_le`, `sampling_error_mean_lt_of_pos`, `classical_mc_mse_decomp`, `classical_mc_mse_bounded_le`, `classical_mc_schedule_achieves_rmse`, `mcGridSize_isBigO`, `mcGridBits_isBigO`, `classical_mc_complexity_softBigO` |

## Mathematical Summary

1. **Unitary Grover-Rudolph preparation and first-iteration error propagation:** We model the
   `n`-qubit quantum state `|ψ_n⟩ = ∑_i √(p_i) |i⟩` in `Cslib.Quantum.Qubits n` and realize each
   Grover-Rudolph iteration as an explicit unitary controlled-`R_y` gate (`controlledRyUnitary`)
   acting on an ancilla qubit `|0⟩`. Exact dyadic angles `arccos √(f^{(m)}(j))` prepare
   `amplitudeState p` (`groverRudolphPrepare_exact`), whereas perturbing only the first
   iteration's left-half probability from `p_l` to `p_l + ε_l` yields the exact erroneous state of
   `\label{neweqn20}` (`groverRudolphPrepare_firstStepError`), shifting the encoded mean to
   `μ' = μ - k ε_l` with `k = μ_R - μ_L ≥ 1` (`DiscreteDist.erroneousMean_eq`,
   `DiscreteDist.one_le_meanGap`).
2. **Main Theorem (`main.tex:213-215`):** For any conditionally unbiased quantum Monte-Carlo
   estimator of `μ'` given the first-step classical binomial estimate `S ~ Bin(N'_s, p_l)`, the
   MSE separates orthogonally (`mse_decomp_of_condExp_zero`) and combines with
   the exact binomial variance `p_l (1 - p_l) / N'_s` (`binomial_err_secondMoment`,
   `bernoulli_samples_proportion_secondMoment`) to enforce
   `N'_s ≥ k² p_l (1 - p_l) / ε̂² ≥ p_l (1 - p_l) / ε̂²` (`main_theorem_sample_lower_bound`).
   Consequently, total computational operations are `Ω(1 / ε̂²)` and `Ω̃(1 / ε̂²)` as `ε̂ → 0⁺`
   (`main_theorem_omega`, `main_theorem_softOmega`, `main_theorem_polylog_overhead`). Joint
   satisfiability on a concrete log-concave distribution (`uniformDensity01_logConcave`) with
   strictly positive quantum variance is witnessed by `main_theorem_nonvacuous_logConcave`.
3. **Digital classical Monte-Carlo complexity (Appendix A):** Combining the repaired `O(1 / N_d)`
   discretization bound, relative sampling error bound, and Popoviciu variance bound yields an
   explicit digital parameter schedule (`mcGridBits`, `mcSampleTol`, `mcSampleCount`) achieving
   RMSE `≤ ε` with `N_d = O(1 / ε)`, `n = O(|log(1 / ε)|)`,
   and total digital complexity `Õ(1 / ε²)` (`classical_mc_complexity_softBigO`).

## Formalization Notes

All core conclusions of `arXiv:2101.02240` (the Main Theorem in Section 3 and the `Õ(1 / ε̂²)`
digital complexity bound in Appendix A) hold as stated. During formalization we documented and
repaired four localized statement discrepancies in the compiled source (`main.tex`), each
accompanied by a compiling witness under standard Lean axioms:

1. **Midpoint upper limit in `\label{eqn130}` (`main.tex:139`):** The numerator integral for the
   left half of `[x_L^i, x_R^i]` is printed as `∫_{x_L^i}^{(x_R^i - x_L^i)/2} p(x) dx` rather than
   using the interval midpoint `(x_L^i + x_R^i) / 2`. When `x_L^i > 0` and `x_R^i < 3 x_L^i`, the
   printed upper limit falls below `x_L^i` and yields a negative value: on `[1, 2]` with uniform
   density `p ≡ 1`, `leftHalfFractionLiteral_neg_on_unit_shifted` shows the printed expression
   evaluates to `-1 / 2` while the midpoint formula `leftHalfFraction` evaluates to `1 / 2`.
2. **Sign of `k` in `\label{neweqn30}` (`main.tex:238-242`):** Equation `\label{neweqn30}` writes
   `μ' = μ - k ε_l` after deriving `μ' = μ + ε_l (μ_L - μ_R)`, while the accompanying prose
   defines `k` as `μ_L - μ_R` (left-half mean minus right-half mean). Because `μ_L ≤ 2^(n-1) - 1 <
   2^(n-1) ≤ μ_R`, `μ_L - μ_R ≤ -1`, so `μ' = μ - (μ_L - μ_R) ε_l` fails for every `ε_l ≠ 0`
   (`DiscreteDist.erroneousMean_literal_sign_false`). Defining `k := μ_R - μ_L` (`meanGap`)
   restores `μ' = μ - k ε_l` (`DiscreteDist.erroneousMean_eq`) with `k ≥ 1`
   (`DiscreteDist.one_le_meanGap`) and leaves `k²` in `\label{eqn250}` unchanged. (Two minor
   intermediate typographical slips in the proof — a missing factor of `2` on the vanishing cross
   term in `main.tex:247` and `N_s` for `N'_s` in `main.tex:263` — cancel in the displayed
   identities and are handled cleanly in `mse_decomp_of_condExp_zero` and
   `binomial_err_secondMoment`.)
3. **Discretization mean and error bound in Appendix A (`\label{eqn70}`, `main.tex:408-422`):**
   - Equation `\label{eqn70}` omits the interval width factor `Δx = x_u - x_l` from the
     left-Riemann sum; for the uniform log-concave density `p ≡ 1 / 2` on `[0, 2]` (`Δx = 2`,
     `μ = 1`), `discretization_literal_missing_dx_false` shows the unscaled sum stays at distance
     at least `1 / 2` from `μ` for all `N_d ≥ 1`.
   - Even when `Δx = 1` (where the literal and width-corrected sums coincide), the `O(1 / N_d²)`
     bound `|μ - μ_d| ≤ (β / 2) (Δx / N_d)²` does not hold: for
     the uniform log-concave density `p ≡ 1` on `[0, 1]` (`β = 0`),
     `discretization_bound_literal_false` proves `|μ - μ_d| = 1 / (2 N_d) > 0 = (β / 2)(Δx / N_d)²`
     for every `N_d ≥ 1`.
   - **Repair:** With the width-corrected left-Riemann sum `discretizedMeanRiemann`,
     `discretization_error_riemann_le` proves `|μ - μ_d| ≤ Δx / N_d + x_u β (Δx)² / (2 N_d)`
     (and `discretization_error_cell_le` proves `0 ≤ μ - μ_d^{cell} ≤ Δx / N_d` for exact cell
     masses). This `O(1 / N_d)` bound still yields `N_d = O(1 / ε) ∈ Poly(1 / ε)`
     (`mcGridSize_isBigO`), `n = O(|log(1 / ε)|)` (`mcGridBits_isBigO`), and overall digital
     complexity `Õ(1 / ε²)` (`classical_mc_complexity_softBigO`), leaving all Appendix A scaling
     conclusions (`\label{eqn201}`–`\label{eqn203}`) intact.
4. **Strict inequality in `\label{eqn190}` at `x_l = 0` (`main.tex:439-441`):** Besides the
   typographical `μ_q` for `μ_d` on the right-hand side of `\label{eqn190}`, the strict
   inequalities `(1 - ε_{s,max}) μ_d < μ_s < (1 + ε_{s,max}) μ_d` can be saturated when `x_l = 0`
   (allowed by `main.tex:398`), because probability mass can be shifted between `X_0 = 0` and
   positive grid points without changing `X_0 · Q_0 = 0`. Theorem
   `sampling_strict_bound_at_zero_false` exhibits a 2-point distribution on `{0, 1}` saturating
   `μ_s = (1 + ε_{s,max}) μ_d`. The non-strict inequalities `sampling_error_mean_le` hold for all
   `x_l ≥ 0`, and the strict inequalities `sampling_error_mean_lt_of_pos` hold whenever `x_l > 0`.
   Additionally, in `\label{eqn200}` (`main.tex:443-450`), the absolute sampling bias bound from
   `\label{eqn190}` carries the factor `μ_d` (`|ε_s| ≤ ε_{s,max} μ_d`), which is incorporated
   explicitly via `mcSampleTol M ε = ε / (4 M)` in `classical_mc_schedule_achieves_rmse` and
   `classical_mc_complexity_softBigO`.
