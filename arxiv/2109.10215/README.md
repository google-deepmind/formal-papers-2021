# Formalization of arXiv:2109.10215

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Average-Case Verification of the Quantum Fourier Transform Enables Worst-Case Phase Estimation** by Noah Linden and Ronald de Wolf (`arXiv:2109.10215`, *Quantum* 6, 872, 2022).

## Source & Attribution

- **Title**: *Average-Case Verification of the Quantum Fourier Transform Enables Worst-Case Phase Estimation*
- **Author(s)**: Noah Linden, Ronald de Wolf
- **Copyright**: Copyright © 2021 Noah Linden, Ronald de Wolf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.10215 (`arXiv:2109.10215v3`); DOI: https://doi.org/10.22331/q-2022-12-07-872
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper shows that verifying an implementation $C$ of the $n$-qubit inverse Quantum Fourier Transform $F_N^{-1}$ ($N = 2^n$) on average over the $N$ Fourier basis states $\ket{\hat{k}} = F_N \ket{k}$ suffices to guarantee worst-case correctness of randomized phase estimation, together with applications to period-finding and amplitude estimation.

All declarations live in `namespace Papers.arxiv_2109_10215` across the standalone modules below. The formalization builds directly on Mathlib and upstream `Cslib` / `CslibFrontier` quantum and probability primitives (`Cslib.Quantum.qft`, `IsDensityMatrix`, `pureState`, `partialTraceRight`, `rootFidelity`, `POVM.basis`, `PMF.uniformOfFintype`, and Hoeffding's inequality `pi_sum_abs_sub_mean_ge_card_mul`).

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2109_10215/Defs.lean` | CPTP channels (`QuantumChannel`), squared Uhlmann fidelity (`fidelity`, `infidelity`), Fourier basis product factorization (Eq. (1)), phase states, controlled-$U$ powers (Eq. (2)–(3)), average infidelity `avgInfidelity`, and circle metric `circleDist`. |
| `Papers/arxiv_2109_10215/QFTTesting.lean` | Classical-input / computational-basis-measurement QFT test and Hoeffding estimation guarantee (`testQFT_mixed`, Theorem 1). |
| `Papers/arxiv_2109_10215/FourierConcentration.lean` | Exact Fourier amplitudes of arbitrary phase states, tail concentration on the $2K$-state window (`fewQFTstates`, Proposition 2 and Appendix proof), and symmetry / midpoint lower bound (Appendix Eq. (9)). |
| `Papers/arxiv_2109_10215/PhaseEstimation.lean` | Randomized phase estimation PMFs, exact $n$-bit phase bound (`bound_nbits`, Theorem 3) and arbitrary-family superposition extension (`bound_nbits_superposition`, Section 3.2), small-support measurement inequality, sharpness, and prefactor optimality (`measuring_small_support`, `measuring_small_support_sharp`, `measuring_small_support_optimal`, Lemma 4), Eq. (5) window bound, worst-case general phase bound (`bound_general`, Theorem 5), and the $K = 4, \eta \le 0.015$ corollary. |
| `Papers/arxiv_2109_10215/PeriodFindingBound.lean` | Unconditional $8/\pi^2$ Fourier trigonometric sum lower bound (`periodFinding_trig_sum_ge`) for Section 4.1 period-finding when $r \nmid 2^n$. |
| `Papers/arxiv_2109_10215/PeriodFinding.lean` | Section 4.1 period-finding: shift eigenstates, exact periodic-state amplitudes, `periodGoodSet`, unconditional $8/\pi^2$ good-outcome probability (`periodFinding_good_prob_ge`), and `(8/π²)(1 - η)` imperfect-QFT bound (`periodFinding_imperfectQFT`). |
| `Papers/arxiv_2109_10215/Applications.lean` | Re-exports `PeriodFinding`, formalizes Brassard et al. amplitude estimation spectral decomposition and error bounds (Section 4.2), plus unconditional non-degenerate joint-hypothesis witnesses (`noisyInvQft`, `witness_main_theorems_nonvacuous`, `witness_amplitudeEstimation_nonvacuous`). |

## Theorem-to-Source Mapping

| Source Claim (`main.tex`) | Lean Declaration (`Papers.arxiv_2109_10215.*`) |
| --- | --- |
| Eq. (1) (`main.tex:96`): product-state form of $F_N \ket{k}$ | `fourierBasis_eq_productState` |
| Theorem 1 (`th:testQFTmixed`, `main.tex:180-199`): average-case QFT verification | `testQFT_mixed`, `testQFT_mixed_hoeffding`, `testQFT_mixed_sample_bound` |
| Eq. (2)–(3) (`main.tex:221-225`): controlled-$U$ action on eigenstate | `controlledPowUnitary_prodState` |
| Proposition 2 (`prop:fewQFTstates`, `main.tex:242-254`, Appendix `main.tex:527-598`) | `fewQFTstates` |
| Appendix Eq. (9) (`eq:PLB`, `main.tex:603-628`): $x = 1/2$ lower bound $8/\pi^2$ | `goodWindow_prob_symm`, `goodWindow_prob_half_ge` |
| Theorem 3 (`th:boundnbits`, `main.tex:305-309`): exact $n$-bit phase estimation | `bound_nbits` |
| Section 3.2 (`main.tex:313-316`): superposition of $n$-bit eigenstates | `partialTraceRight_controlledPowUnitary_superposition`, `bound_nbits_superposition` |
| Lemma 4 (`lem:measuringsmallsupport`, `main.tex:336-356`): small-support bound, sharpness & optimality | `measuring_small_support_general`, `measuring_small_support`, `measuring_small_support_sharp`, `measuring_small_support_optimal` |
| Section 3.3 Eq. (5) (`eq:errmorethannbits`, `main.tex:381-388`): window error bound | `bound_general_window` |
| Theorem 5 (`th:bound1`, `main.tex:394-402`): general worst-case phase estimation | `bound_general` |
| Section 3.3 (`main.tex:404-411`): $K = 4, \eta \le 0.015$ numeric bound $< 0.497$ | `bound_general_K4_example` |
| Section 4.1 (`main.tex:416-459`): period-finding with average-case-correct inverse QFT | `shiftUnitary_invQftBasis`, `qft_periodicState_apply`, `norm_sq_qft_periodicState_of_dvd`, `norm_sq_qft_periodicState_ge`, `periodFinding_trig_sum_ge`, `periodGoodSet`, `mem_periodGoodSet_iff_mod`, `periodFinding_good_prob_ge`, `periodFinding_imperfectQFT_reduction`, `periodFinding_dvd_imperfectQFT`, `periodFinding_imperfectQFT` |
| Section 4.2 (`main.tex:461-492`): amplitude estimation with average-case-correct inverse QFT | `orthonormal_groverEigenvectors`, `groverUnitary_eigenvector_pos`, `groverUnitary_eigenvector_neg`, `amplitudeInit_eq_sum_eigenvectors`, `amplitudeEstimation_bound`, `amplitudeEstimation_sin_bound` |

## Modeling Choices

- **Index carrier**: $n$-qubit computational basis states are indexed by `ZMod (2 ^ n)` to match `Cslib.Quantum.qft (2 ^ n)`, with explicit bijection `bitsEquivZMod` to `(Fin n → Bool)` establishing the product-state factorization (Eq. (1)).
- **Domain guard $K \ge 2$**: In `fewQFTstates` (Proposition 2) and `bound_general` (Theorem 5), the hypothesis `2 ≤ K` guards the `1 / (K - 1)` denominator against division by zero at `K = 1`. No extra `2K ≤ 2^n` or `K η ≤ 1/2` assumption is needed: when `2^n ≤ 2K` the good window is all of `ZMod (2^n)`, and when `K η ≥ 1/2` the bound exceeds `1`.
- **Section 3.2 eigenstate families**: `bound_nbits_superposition` quantifies over an arbitrary finite orthonormal family `v : α → EuclideanSpace ℂ κ` with `n`-bit eigenphases `k a / 2^n`, allowing superpositions over any subset of eigenstates without requiring a full $2^n$-element eigenbasis.
- **Period-finding**: For Section 4.1, `norm_sq_qft_periodicState_of_dvd` handles `r ∣ 2^n`, `norm_sq_qft_periodicState_ge` gives the single-term `4p / (π² N)` bound under `p |δ| r ≤ N / 2`, `periodFinding_good_prob_ge` establishes the unconditional `8 / π²` probability bound over `periodGoodSet n r` for all `0 < r < 2^n` and `s < r`, and `periodFinding_imperfectQFT` gives the `(8 / π²) (1 - η)` success probability under an imperfect inverse QFT.

## Formalization Notes

- **Lemma 4 sharpness (`main.tex:353-356`)**: `measuring_small_support_sharp` explicitly asserts unit normalization (`‖φ‖ = 1`), strict positivity (`0 < ...`), equality of both quadratic forms, and the closed-form value `|T|² / ∑_{j ∈ T} |β_j|⁻²`, complemented by `measuring_small_support_optimal` proving that no real constant `c < |T|` satisfies the operator inequality.
- **Periodic superposition count `p` (`main.tex:422`)**: The text states that `p = |{z : 0 ≤ s + z r < N}|` is `⌈N / r⌉`; more precisely, `p = ⌊(N - 1 - s) / r⌋ + 1`, which equals `⌈N / r⌉` when `s < N mod r` (or `r ∣ N`) and `⌊N / r⌋` when `r ∤ N` and `s ≥ N mod r`. `periodicCount` uses the exact count `(2^n - 1 - s) / r + 1`.
- **Intermediate sine inequality in Section 4.1 (`main.tex:450`)**: The step `sin(π p δ r / N)² ≥ ((2 / π) π p δ r / N)²` assumes `p |δ| r ≤ N / 2`. When `|δ| ≤ 1/2`, `p = ⌊N / r⌋` satisfies `p r ≤ N` (so `p |δ| r ≤ N / 2`), whereas if `p = ⌈N / r⌉` and `N mod r > r / 2`, one can have `p r / 2 > N / 2`. Accordingly, `norm_sq_qft_periodicState_ge` carries the exact hypothesis `p |δ| r ≤ N / 2`, while `periodFinding_good_prob_ge` bypasses the single-term bound and establishes the unconditional `≥ 8 / π²` total probability over `periodGoodSet n r` (matching the proof strategy of Footnote 8 at `main.tex:452`) for all `0 < r < 2^n` and `s < r`.
- **Theorem-to-source equation numbering**: `main.tex` numbers the Appendix lower bound as Eq. (9) (`eq:PLB`, `main.tex:603`) and the Section 3.3 window bound as Eq. (5) (`eq:errmorethannbits`, `main.tex:381`).
