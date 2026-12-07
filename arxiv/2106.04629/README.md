# New Competitive Semi-online Scheduling Algorithms for Small Number of Identical Machines (`arXiv:2106.04629v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Debasis Dwibedy and Rakesh Mohanty, *New Competitive Semi-online Scheduling Algorithms for Small Number of Identical Machines* (`arXiv:2106.04629v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *New Competitive Semi-online Scheduling Algorithms for Small Number of Identical Machines*
- **Author(s)**: Debasis Dwibedy, Rakesh Mohanty
- **Copyright**: Copyright © 2021 Debasis Dwibedy, Rakesh Mohanty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.04629v1 (`arXiv:2106.04629v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The source paper studies deterministic semi-online scheduling on two and three identical parallel machines with makespan minimization (`P_2 | Decr, Sum | C_{max}` and `P_3 | Decr, Sum | C_{max}`), where jobs arrive in non-increasing order (`Decr`) and the total processing time (`Sum`) is known in advance. It introduces four deterministic semi-online algorithms (`2DS`, `I2DS`, `3DS`, `I3DS`) and states nine theorems (three lower bounds and six upper bounds) across the equal-size (`I_1`) and strictly decreasing (`I_2`) job-sequence patterns.

All definitions, algorithms, and theorems are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of the canonical identical-machine scheduling definitions (`load`, `prefixLoad`, `makespan`, `optMakespan`, `listSchedule`, and Graham's LPT theorem) from `CslibFrontier.Algorithms.Lean.Scheduling.{IdenticalMachines, LPT}`.

- **Proved unconditionally (5 theorems):** Theorems 2, 3, 5 (with the exact rational ratio `7 / 6` derived on `main.tex:269`), 6, and 7 are proved in full under standard Lean axioms.
- **Formally refuted (4 theorems):** Theorems 1, 4, 8, and 9 are false as stated against the true optimal offline makespan `optMakespan` (and Theorems 4, 8, and 9 are likewise false against the Table 1 fractional lower bound `max((∑ p_i) / m, max_i p_i)`). Each is refuted by a public disproof theorem under standard Lean axioms retaining all standing and local hypotheses, paired with non-vacuity witnesses and sharp positive companion upper bounds (`3 / 2`) for `2DS` and `3DS`.
- **Omitted downstream results:** None; all nine theorems are logically independent statements and every one is either proved or formally refuted.

## Formalization Notes

1. **Optimal offline makespan (`main.tex:54`) vs. Table 1 fractional lower bound (`main.tex:81`) and Theorem 1 (`main.tex:141-143`, `arXiv:2106.04629v1`)**: Section 1 (`main.tex:54`) defines `C_{OPT}` as the minimum makespan achieved over all offline schedules (`Cslib.Algorithms.Lean.Scheduling.optMakespan`), whereas Table 1 (`main.tex:81`) writes `C_{OPT} = max((1 / m) * ∑ p_i, p_{max})`. The latter quantity (formalized as `Papers.arxiv_2106_04629.fractionalLowerBound`) is in general strictly smaller than `optMakespan` (e.g., on `![1, 1, 1]` with `m = 2`, `fractionalLowerBound 2 = 3 / 2` whereas `optMakespan 2 = 2`). Using `fractionalLowerBound` in the 3-job proof of Theorem 1 (`main.tex:144-154`) led to the claimed `1.33` (`4 / 3`) competitive ratio lower bound for every deterministic semi-online algorithm on `P_2 | Decr, Sum | C_{max}` (`Papers.arxiv_2106_04629.theorem1_fractional_lower_bound`), which is contradicted against the true offline optimum `optMakespan` by Graham's deterministic online list-scheduling rule (`Papers.arxiv_2106_04629.listScheduleAlg 2 ℝ`, reusing `Cslib.Algorithms.Lean.Scheduling.IsListSchedule.makespan_le_optMakespan_of_antitone`), achieving ratio at most `7 / 6 ≈ 1.167 < 1.33 < 4 / 3` on every `Decr` instance (`Papers.arxiv_2106_04629.theorem1_refuted`, `Papers.arxiv_2106_04629.not_theorem1`, `Papers.arxiv_2106_04629.not_theorem1_sup`).
2. **Two-decimal truncation of rational ratios (`main.tex:147, 204, 269, 297, 394`)**: Throughout `main.tex`, the exact fractions `4 / 3`, `7 / 6`, and `10 / 9` derived inside proofs are written as the two-decimal truncations `1.33`, `1.16`, and `1.11` in theorem statements. For Theorem 5 (`main.tex:259-270`), the proof derives `7 / 6` (`main.tex:269`), which holds universally for all nonnegative `Antitone` sequences against `optMakespan 2` (`makespan_algI2DS_le_seven_sixths`, `theorem5`) and is attained with equality on `![9, 7, 5, 3]` (`theorem5_tight`, showing `7 / 6 > 1.16`). Against `fractionalLowerBound 2`, even with `Sum = 12`, `n = 3`, and `p_j ≥ 3`, `![9 / 2, 4, 7 / 2]` gives `15 / 2 / 6 = 5 / 4 > 7 / 6` (`theorem5_fractional_counterexample`).
3. **Proof repairs for Theorems 2 and 6 (`main.tex:162-167, 274-299`)**: In `main.tex:166`, the 3-job sequence `(12k/25, 7k/25, 6k/25)` has true offline optimum `13k/25` rather than `k/2`, and in `main.tex:292-295`, each 4-job sequence `σ_1..σ_4` has true offline optimum `10` rather than `9`. Nevertheless, both theorem statements are mathematically true against `optMakespan` (and `fractionalLowerBound`): `theorem2_strong` / `theorem2` establish a `83 / 75 > 26 / 25 = 1.04` lower bound via a 6-job `I_2` adversary family (`Sum = 1800`, `C_{OPT} = 900`), and `theorem6` / `theorem6_decimal` establish a `10 / 9 > 1.11` lower bound via a 7-job `Decr` adversary family (`Sum = 54`, `C_{OPT} = 18`).
4. **Algorithm `2DS` and Theorem 4 (`main.tex:207-229`, `arXiv:2106.04629v1`)**: Theorem 4 (`main.tex:207-209`) claims the upper bound `C_{2DS} / C_{OPT} ≤ 1.33` (`4 / 3`) for Algorithm `2DS` on `P_2 | Decr, Sum | C_{max}` with `I_2`. Its proof (`main.tex:222-223`) evaluates only a 3-job sequence `(p_{max}, p_{max} - 1, p_{max} - 2)` and does not rule out 4-job `I_2` sequences where only `J_1` fits on `M_1` and the remaining three jobs go to `M_2`. On `![12, 10, 9, 8]` (`n = 4 ≥ 3`, `p_j ≥ 8`), `2DS` incurs makespan `27` vs. `optMakespan 2 ≤ 20` (`27 / 20 = 1.35 > 4 / 3 > 1.33`) and `fractionalLowerBound 2 = 39 / 2` (`18 / 13 > 4 / 3`), refuting the literal statement in `Papers.arxiv_2106_04629.theorem4_refuted`, `Papers.arxiv_2106_04629.not_theorem4`, and `Papers.arxiv_2106_04629.theorem4_refuted_fractional`; its true tight ratio on `Decr` is `3 / 2` (`Papers.arxiv_2106_04629.makespan_alg2DS_le_three_halves`).
5. **Algorithm `3DS` and Theorem 8 (`main.tex:339-351`, `arXiv:2106.04629v1`)**: Theorem 8 (`main.tex:339-341`) claims the upper bound `C_{3DS} / C_{OPT} ≤ 1.2` (`6 / 5`) for Algorithm `3DS` on `P_3 | Decr, Sum | C_{max}` with `I_2` and `n ≥ 4`. The minimal-counterexample reduction in `main.tex:343-345` truncates a sequence `σ` to a prefix `σ_1`, which alters `Sum` and therefore changes the `(1 / 3) * Sum` threshold used by `3DS`. On `![17, 15, 14, 13, 12, 11]` (`n = 6 ≥ 4`, `p_j ≥ 11`), every schedule satisfying `Is3DSSchedule` (under any tie-breaking rule between `M_2` and `M_3`) incurs makespan `38` vs. `optMakespan 3 ≤ 28` (`19 / 14 ≈ 1.357 > 6 / 5 = 1.2`), refuting the literal statement in `Papers.arxiv_2106_04629.theorem8_refuted`, `Papers.arxiv_2106_04629.not_theorem8`, and `Papers.arxiv_2106_04629.theorem8_refuted_fractional`; the true sharp ratio of `3DS` on `Decr` is `3 / 2` (`Papers.arxiv_2106_04629.makespan_is3DSSchedule_le_three_halves`).
6. **Algorithm `I3DS` (`main.tex:354-377`) and Theorem 9 (`main.tex:380-409`, `arXiv:2106.04629v1`)**: Theorem 9 (`main.tex:380-382`) claims the upper bound `C_{I3DS} / C_{OPT} ≤ 1.11` (`10 / 9`) for Algorithm `I3DS` on `P_3 | Decr, Sum | C_{max}` with `I_2`, `n ≥ 4`, and `p_n ≥ 3`. Line 364 of Algorithm `I3DS` tests `l_1 + p_i ≤ (10 / 27) * Sum` before assigning to `M_2`, whereas the proof (`main.tex:389`) tests `l_2 + p_i ≤ (10 / 27) * Sum`. Both variants are formalized (`algI3DS` and `algI3DSIntended`), and both are refuted under all hypotheses of Theorem 9—including `Sum = 27`, `n = 4 ≥ 4`, `p_j ≥ 3.1`, and `I_2`—by `![21 / 2, 101 / 10, 33 / 10, 31 / 10]` (where `p_1, p_2 > 10` both land on `M_3`, giving makespan `103 / 5` vs. `optMakespan 3 = fractionalLowerBound 3 = 21 / 2`, ratio `206 / 105 ≈ 1.962 > 10 / 9`: `Papers.arxiv_2106_04629.theorem9_refuted_normalized`, `Papers.arxiv_2106_04629.theorem9_intended_refuted_normalized`, `Papers.arxiv_2106_04629.not_theorem9`, `Papers.arxiv_2106_04629.not_theorem9_sum27`, `Papers.arxiv_2106_04629.not_theorem9_intended`, `Papers.arxiv_2106_04629.not_theorem9_intended_sum27`), and `algI3DSIntended` is further refuted with `p_1 < (1 / 3) * Sum` by `![51 / 10, 46 / 10, 45 / 10, 44 / 10, 43 / 10, 41 / 10]` (ratio `≥ 32 / 23 ≈ 1.391`: `Papers.arxiv_2106_04629.theorem9_intended_refuted_small_first`).

## Theorem and Algorithm Mapping

| Source item (`main.tex`) | Status | Lean declaration(s) in `Papers.arxiv_2106_04629` |
| :--- | :--- | :--- |
| Table 1 (`L64-85`) | Formalized | `Cslib.Algorithms.Lean.Scheduling.{load, prefixLoad, makespan, optMakespan}`, `fractionalLowerBound` |
| Theorem 1 (`L141-143`) | Refuted (`optMakespan`) | `theorem1_refuted`, `not_theorem1`, `not_theorem1_sup`, `theorem1_fractional_lower_bound` |
| Theorem 2 (`L162-164`) | Proved | `theorem2`, `theorem2_strong` |
| Algorithm 1 `2DS` (`L170-187`) | Formalized | `alg2DS`, `alg2DS_schedule_eq_zero_iff`, `alg2DS_schedule_eq_one_iff` |
| Theorem 3 (`L195-198`) | Proved | `makespan_alg2DS_equalJobs`, `theorem3`, `theorem3_fractional` |
| Theorem 4 (`L207-209`) | Refuted + `3 / 2` bound | `theorem4_refuted`, `not_theorem4`, `theorem4_refuted_fractional`, `makespan_alg2DS_le_three_halves` |
| Algorithm 2 `I2DS` (`L239-256`) | Formalized | `algI2DS`, `algI2DS_schedule_eq_zero_iff`, `algI2DS_schedule_eq_one_iff` |
| Theorem 5 (`L259-261`) | Proved (exact `7 / 6`) | `makespan_algI2DS_le_seven_sixths`, `theorem5`, `theorem5_tight`, `theorem5_fractional_counterexample` |
| Theorem 6 (`L274-276`) | Proved | `theorem6`, `theorem6_decimal` |
| Algorithm 3 `3DS` (`L302-320`) | Formalized | `Is3DSSchedule`, `alg3DS`, `is3DSSchedule_alg3DS` |
| Theorem 7 (`L324-326`) | Proved | `makespan_is3DSSchedule_equalJobs`, `theorem7`, `theorem7_alg3DS`, `theorem7_fractional` |
| Theorem 8 (`L339-341`) | Refuted + `3 / 2` bound | `theorem8_refuted`, `not_theorem8`, `theorem8_refuted_fractional`, `makespan_is3DSSchedule_le_three_halves` |
| Algorithm 4 `I3DS` (`L354-377`) | Formalized (2 variants) | `algI3DS`, `algI3DSIntended`, `algI3DS_schedule_eq`, `algI3DSIntended_schedule_eq` |
| Theorem 9 (`L380-382`) | Refuted (both variants) | `theorem9_refuted_normalized`, `theorem9_intended_refuted_normalized`, `theorem9_intended_refuted_small_first`, `not_theorem9`, `not_theorem9_sum27`, `not_theorem9_intended`, `not_theorem9_intended_sum27` |
| Non-vacuity witnesses | Proved | `twoMachines_nonvacuity`, `threeMachines_nonvacuity` |

## Modules

- `Papers/arxiv_2106_04629/Defs.lean`: Core definitions, `SemiOnlineAlg`, `fractionalLowerBound`, `listScheduleAlg`, `alg2DS`, `algI2DS`, `Is3DSSchedule`, `alg3DS`, `algI3DS`, `algI3DSIntended`, and step-characterization API.
- `Papers/arxiv_2106_04629/TwoMachines.lean`: Section 3.1 results (`P_2 | Decr, Sum | C_{max}`), Theorems 1–5, companion bounds, and two-machine non-vacuity witness.
- `Papers/arxiv_2106_04629/ThreeMachines.lean`: Section 3.2 results (`P_3 | Decr, Sum | C_{max}`), Theorems 6–9, companion bounds, and three-machine non-vacuity witness.
- `Papers/arxiv_2106_04629.lean`: Root re-export module for `Papers.arxiv_2106_04629`.

## Upstream Library Reuse

- `CslibFrontier.Algorithms.Lean.Scheduling.IdenticalMachines`: `load`, `prefixLoad`, `makespan`, `optMakespan`, `listSchedule`, `isListSchedule_listSchedule`, `sum_load`, `sum_prefixLoad`, `sum_le_card_nsmul_optMakespan`, `le_optMakespan`, `load_le_of_forall_completion_le`.
- `CslibFrontier.Algorithms.Lean.Scheduling.LPT`: `IsListSchedule.makespan_le_optMakespan_of_antitone` (Graham's `(4 / 3 - 1 / (3 * m))` LPT bound, used to refute Theorem 1).
