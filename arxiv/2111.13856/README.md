# Benchmarks for Quantum Computers from Shor's Algorithm (`arXiv:2111.13856`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of E. D. Davis, *Benchmarks for quantum computers from Shor's
algorithm* (`arXiv:2111.13856`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2111_13856`.

## Source & Attribution

- **Title**: *Benchmarks for quantum computers from Shor's algorithm*
- **Author(s)**: E. D. Davis
- **Copyright**: Copyright © 2021 E. D. Davis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.13856 (`arXiv:2111.13856v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The formalization covers all analytical, quantum period-finding, asymptotic, and number-theoretic
results in `main.tex` (Sections 1–5 and Appendices A–C), building on
canonical upstream declarations from `Mathlib`, `TauCeti`, and `CslibFrontier`:

- **Quantum period-finding and total success probability (Section 2, Appendix A):** Uses
  `Cslib.Quantum.qft` and `Cslib.Quantum.measureProb` to model the post-QFT period-finding register
  state, proves the exact Fejér/sinc-ratio structure factor (`eq:explicitS`), continued-fraction
  recovery (`Real.exists_rat_eq_convergent`), the Appendix A frequency-offset reductions (`eq:Delta`,
  `eq:deltajalt`, `eq:DeltaSimple`, `eq:reducedPtotal`, `eq:Ptotq0`), the general useful-outcome
  probability decomposition `eq:genresult`, and the exact power-of-two formula `eq:ro1`.
- **Large-`r` approximation and limiting probability (Sections 1 and 3, Appendix B):** Proves the
  normalized-sinc bounds, superposition-size bounds, sharp endpoint estimate, and large-`r`
  approximation `P_tot^(𝔮) = P^(𝔮)(r_o) + O(1/r)` (`eq:domC`). Evaluates the limiting sequence
  `P_∞^(𝔮)` (`eq:Pq`) as an integral of `sinc²`, proves strict monotonicity, characterizes the
  50% threshold `1/2 < P_∞^(𝔮) ↔ 0 ≤ 𝔮`, and constructs the unique entire extension `z ↦ P_∞(z)`.
- **Euler–Maclaurin asymptotics (Section 3, Appendix C, Table 3):** Uses
  `TauCeti.sum_Icc_eq_eulerMaclaurin` to prove the master representation (`eq:EMexp`), the
  `O(r_o⁻⁶)` expansion for `𝔮 ≥ 1` (`eq:asympq`), the Appendix C identities (`eq:a0i1`, `eq:fexp`)
  and `O(r_o⁻³)` expansion for `𝔮 = 0` (`eq:asymp0`), the `O(r_o⁻²)` expansion and residue-class
  limit for `𝔮 < 0` (`eq:asympn`, Table 3 `tb:qc3`), and the eventual lower-bound inequality
  `P_∞^(𝔮) < P^(𝔮)(r_o)` for `𝔮 ≥ 0`.
- **Semiprime benchmarking choices and Jacobi-symbol classification (Section 4, Table 1):** Uses
  `ZMod.unitsChineseRemainder`, `ZMod.isSquare_iff_unitsChineseRemainder`, `jacobiSym`, `legendreSym`,
  and `ArithmeticFunction.carmichael` to formalize the Childs–van Dam factoring criterion, Choice L
  and Choice L̄ cardinalities, Leander's conditional success probability (`eq:Leander`) and `≥ 3/4`
  lower bound, Schemes A and B certainty, the random-choice `≥ 1/2` lower bound, the Jacobi symbol
  formulas (`eq:minus1`, `eq:plus2`), all six rows of Table 1, the power sign test `s_k`, order
  bounds (`eq:rbound`, `eq:rmax`), register-size comparison, and concrete semiprime witnesses.

## Module Structure

- `Papers/arxiv_2111_13856.lean`: Top-level umbrella re-exporting all nine submodules.
- `Papers/arxiv_2111_13856/Defs.lean`: Register sizes (`minRegisterSize`, `minIncrement`,
  `shorRegisterSize`), `superpositionSize`, `normSinc`, `sineIntegral`, `limitSuccessProbReal`,
  `limitSuccessProb`, `absLeastResidues`, `oddPart`, and `sincSqSum`.
- `Papers/arxiv_2111_13856/PeriodFinding.lean`: QFT state `qftPeriodState`, `structureFactor`,
  `condMeasureProb`, continued-fraction recovery, and Appendix A reductions.
- `Papers/arxiv_2111_13856/TotalProbability.lean`: Useful outcomes, `totalSuccessProb`,
  `endpointCorrection`, `totalSuccessProb_eq_genresult`, and `r_o = 1` exact formula.
- `Papers/arxiv_2111_13856/LargeRExpansion.lean`: Appendix B analytic bounds, `relativeOffset`,
  `endpointTerm`, sharp endpoint bound and counterexample, and `eq:domC`.
- `Papers/arxiv_2111_13856/LimitProbability.lean`: Integral formula for `P_∞^(𝔮)`, monotonicity,
  `P_∞^(𝔮) > 1/2 ↔ 𝔮 ≥ 0`, and unique entire extension `limitSuccessProbEntire`.
- `Papers/arxiv_2111_13856/Asymptotics.lean`: Euler–Maclaurin formula (`eq:EMexp`), expansions for
  `𝔮 ≥ 1`, `𝔮 = 0` (Appendix C), and `𝔮 < 0` (`scaledDeviation`, Table 3), and eventual lower bound.
- `Papers/arxiv_2111_13856/SemiprimeChoices.lean`: CRT order decomposition, Childs–van Dam
  criterion, Choice L / Choice L̄ definitions, and failure counts by 2-adic valuation.
- `Papers/arxiv_2111_13856/ChoiceProbabilities.lean`: Legendre/Jacobi criteria, Choice L / Choice L̄
  cardinalities, Leander's formula (`eq:Leander`), Schemes A & B, and random-choice lower bound.
- `Papers/arxiv_2111_13856/JacobiOrders.lean`: Jacobi evaluations (`eq:minus1`, `eq:plus2`), Table 1
  classification, `powerSignTest`, Carmichael order bounds (`eq:rbound`, `eq:rmax`), register-size
  comparison, and concrete semiprime witnesses.

## Main Results

| Source reference (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2111_13856.*`) |
| :--- | :--- |
| §1 `eq:mqdef`, `𝔮_min` (`L74-80`) | `minRegisterSize`, `minIncrement`, `minRegisterSize_intCast_eq`, `two_mul_le_pow_minRegisterSize_iff`, `minRegisterSize_zero_eq_ceil_iff` |
| §1 `eq:Pq`, Fig. 1 (`L85-109`) | `limitSuccessProb`, `limitSuccessProbReal`, `limitSuccessProb_eq_integral`, `strictMono_limitSuccessProb`, `half_lt_limitSuccessProb_iff`, `limitSuccessProbEntire`, `eq_limitSuccessProbEntire_of_eq_two_zpow` |
| §2 `eq:explicitS`, QFT & CF (`L193-267`) | `qftPeriodState`, `measureProb_qftPeriodState_singleton`, `structureFactor_eq_normSinc_sq`, `exists_convergent_eq_div` |
| §2 & App. A (`L268-395, 838-874`) | `sum_Ico_freqOffset_eq`, `sum_condMeasureProb_nearestFreq_eq`, `measureProb_qftPeriodState_usefulOutcomes`, `totalSuccessProb_eq_genresult` |
| §3 `eq:ro1`, `eq:domC`, App. B (`L410-445, 875-918`) | `totalSuccessProb_eq_one_sub_inv_of_oddPart_eq_one`, `abs_endpointTerm_le`, `exists_bound_totalSuccessProb_sub_sincSqSum` |
| §3 `eq:EMexp`, `eq:asympq` (`L457-466, 921-928`) | `sincSqSum_eulerMaclaurin`, `exists_asymp_sincSqSum_of_pos` |
| §3 & App. C `eq:asymp0`, `eq:a0i1`, `eq:fexp` (`L468-475, 931-954`) | `endpointZero_eq`, `integral_zero_endpointZero_eq`, `normSinc_sq_endpointZero_eq`, `deriv_normSinc_sq_endpointZero_eq`, `exists_asymp_sincSqSum_zero` |
| §3 `eq:asympn`, Table 3 `tb:qc3`, lower bound (`L479-502, 780-781`) | `scaledDeviation`, `exists_asymp_sincSqSum_of_neg`, `tendsto_scaledDeviation_of_neg`, `eventually_limitSuccessProb_lt_sincSqSum` |
| §4.1 CRT & Childs–van Dam (`L545-628`) | `orderOf_eq_lcm_unitsChineseRemainder`, `shorFactorSucceeds_iff_padicValNat_ne`, `shorFactorSucceeds_iff_candidate_prime`, `card_fail_odd_odd`, `card_fail_odd_even`, `card_fail_even_odd`, `three_mul_card_fail_even_even` |
| §4.2 `eq:Leander`, Schemes A & B (`L124-153, 629-680`) | `jacobiSym_units_eq_neg_one_pow`, `card_isChoiceL`, `card_isChoiceLBar`, `leander_conditional_prob`, `leander_conditional_prob_ge`, `choiceL_succeeds_of_eq`, `choiceLBar_succeeds_of_lt`, `choiceLBar_conditional_prob`, `random_success_prob_ge` |
| §4.3 `eq:minus1`, `eq:plus2`, Table 1, `s_k` (`L681-717`) | `jacobiSym_neg_one_semiprime`, `jacobiSym_two_semiprime`, `table1_neg_one_eq_neg_one`, `table1_neg_one_eq_one_qnr`, `table1_neg_one_eq_one_qr`, `table1_two_eq_neg_one`, `table1_two_eq_one_qnr`, `table1_two_eq_one_qr`, `powerSignTest_eq_neg_one_pow`, `powerSignTest_eq_one_of_lt`, `powerSignTest_eq_neg_one_at_cq` |
| §4.4 `eq:rbound`, `eq:rmax`, `m_Sh` (`L718-766`) | `choiceL_max_twoVal_bounds`, `choiceLBar_max_twoVal_eq`, `even_orderOf_of_isChoiceL`, `even_orderOf_of_isChoiceLBar`, `carmichael_semiprime`, `orderOf_le_div_two_pow_cq`, `orderOf_lt_rmax`, `shorRegisterSize_delta_nonneg`, `shorRegisterSize_eq_minRegisterSize_of_not_pow_two`, `witness_semiprime_fifteen`, `witness_semiprimes_table1` |

## Formalization Notes

During formalization of `arXiv:2111.13856`, two minor boundary refinements arose relative to literal
statements in `main.tex`. In both cases the underlying results of
the paper hold with sharp hypotheses, and both the boundary counterexamples and the sharp repairs
are formally proved under standard Lean axioms.

1. **Power-of-two boundary in the register-size identities (`main.tex:35, 63, 99` and
   `main.tex:763`, `arXiv:2111.13856`).**
   Equation `eq:mqdef` (`main.tex:74-76`) defines $\mathfrak{m}_{\mathfrak{q}}$ as the smallest
   positive integer satisfying the strict inequality $2^{\mathfrak{m}_{\mathfrak{q}}} > 2^{\mathfrak{q}} r^2$.
   When $r = 2^n$ is a power of two, $2 \log_2 r = 2n$ is an integer, so the strict inequality forces
   $\mathfrak{m}_0 = 2n + 1$ whereas $\lceil 2\log_2 r \rceil = 2n$. The formalization records both
   the sharp equivalence `minRegisterSize_zero_eq_ceil_iff` (showing $\mathfrak{m}_0 = \lceil 2\log_2 r \rceil$
   if and only if $r$ is not a power of two) and the explicit counterexample
   `minRegisterSize_zero_two_ne_ceil` (at $r = 2$, $\mathfrak{m}_0 = 3 \neq 2 = \lceil 2\log_2 2 \rceil$).
   The same power-of-two boundary affects the register-size identity $m_{\mathrm{Sh}} = \mathfrak{m}_{2 c_q + \Delta}$
   at `main.tex:763`: `shorRegisterSize_eq_minRegisterSize_of_not_pow_two` proves the identity
   whenever $r = \operatorname{ord}_N(b)$ is not a power of two, while
   `shorRegisterSize_fifteen_counterexample` shows that for $N = 5 \cdot 3 = 15$ ($c_q = 1$) and
   $b = 2$ ($r = 4 = 2^2$), $\Delta = 2$, $m_{\mathrm{Sh}} = 8$, and $\mathfrak{m}_{2 c_q + \Delta} = \mathfrak{m}_4 = 9 \neq 8$.
   (Note that the paper itself treats power-of-two periods separately via `eq:ro1`.)

2. **Uniform-in-`r` suppression order of the endpoint correction term (`main.tex:411-413`,
   `arXiv:2111.13856`).**
   At `main.tex:411-413`, the text remarks that nonzero endpoint-correction terms $\epsilon_k(\mathfrak{q})$
   in `eq:genresult` are suppressed by at least three powers of $r$ relative to the dominant large-$r$
   contribution. Using the exact definition of `endpointTerm`, `abs_endpointTerm_le` proves the sharp
   upper bound $\lvert \mathrm{endpointTerm}(r, k, \mathfrak{q}) \rvert \le 8 / (r_{\mathrm{o}} r^2)$
   for all $r \ge 2$, $k < r$, and $\mathfrak{q} \ge 1$. This is indeed $O(1/r^3)$ whenever $n_r = v_2(r)$
   is bounded (and vanishes identically when $r$ is odd), so it has no effect on any asymptotic
   approximation in Section 3 or Appendix B (where $O(1/r^2) = o(1/r)$ is already absorbed into the
   $O(1/r)$ remainder of `exists_bound_totalSuccessProb_sub_sincSqSum`). However, when $r_{\mathrm{o}}$
   is held fixed while $n_r \to \infty$, `endpointTerm_three_mul_two_pow_ge` and
   `not_endpointTerm_uniform_inv_cube` prove that along $r_n = 3 \cdot 2^n$ ($k = 0$, $\mathfrak{q} = 1$),
   $\lvert \mathrm{endpointTerm}(r_n, 0, 1) \rvert \ge 1 / (4000 r_n^2)$, so no uniform $O(1/r^3)$
   bound holds across all $r$ without restricting $n_r$ or $r_{\mathrm{o}}$.
