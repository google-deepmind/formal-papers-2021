# Effects of Quantization on the Multiple-Round Secret-Key Capacity

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2105.01350v3` in `namespace Papers.arxiv_2105_01350`.

## Source & Attribution

- **Title**: *Effects of Quantization on the Multiple-Round Secret-Key Capacity*
- **Author(s)**: Onur Günlü, Ueli Maurer, João Ribeiro
- **Copyright**: Copyright © 2021 Onur Günlü, Ueli Maurer, João Ribeiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.01350 (`arXiv:2105.01350v3`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, protocol model, intermediate expansion, equation, theorem, remark,
and corollary of `arXiv:2105.01350v3` is formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved
conjecture hypotheses. The concluding discussion in Section IV regarding the conjectured linear
decay of the unquantized secret-key capacity is prose discussion rather than a theorem statement
assumed by any result of the paper.

In Definition 1 (``), Eq. (3) writes $Z^n$ in the strong-secrecy display while
the surrounding prose in Section II ("all parties apply a one-bit uniform quantizer to its observed
Gaussian symbols to obtain $X_q^n$, $Y_q^n$, and $Z_q^n$"), Section II.A ("remove the assumption
that Eve has to apply a one-bit uniform quantizer ... to $Z^n$"), and Section III ("where Alice,
Bob, and Eve apply a uniform one-bit quantization ... to obtain $X_q^n$, $Y_q^n$, and $Z_q^n$")
specify that $S^q_{\mathcal{W}}(Q)$ conditions Eve on $Z_q^n$ and Corollary 1 removes Eve's
quantization to condition on $Z^n$. Both secrecy notions and their corresponding capacities
(`quantizedSKCapacitySet` for $Z_q^n$ and `unquantizedEveSKCapacitySet` for $Z^n$) are formalized
explicitly and linked by the data-processing inequality
`SKProtocol.quantizedEveLeakage_le_unquantizedEveLeakage`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2105_01350.lean` | Top-level umbrella re-exporting all modules for `arXiv:2105.01350v3`. |
| `Papers/arxiv_2105_01350/SatelliteModel.lean` | BPSK+AWGN satellite source measures (`satelliteSingleMeasure`, `satelliteBlockMeasure`, Fig. 1), one-bit uniform quantizer (`quantize`, `quantizeVec`), Gaussian-to-BSC crossover probabilities `aliceCrossover` ($\varepsilon$, Eq. (6)) and `eveCrossover` ($\gamma$, Eq. (7)), exact joint quantized PMF, and base-2 conditional mutual information (`condMutualInfoBits`). |
| `Papers/arxiv_2105_01350/ScalingReduction.lean` | General-variance `(σ², σ², σ_E²)` satellite source (`satelliteGeneralSingleMeasure`), WLOG scaling reduction `satelliteGeneralSingleMeasure_map_div_eq` and `condMutualInfoBits_general_eq` (Section II, line 354), almost-sure `w · sgn` agreement (`quantize_singleX_eq_mul_sign_ae`), and `{-w, +w}` alphabet invariance (`condMutualInfoBits_bpskVal_eq`, Section II, line 356). |
| `Papers/arxiv_2105_01350/Defs.lean` | Multi-round interactive SK agreement protocol structure (`SKProtocol`), joint probability space (`ProtocolSpace`, `protocolMeasure`), and round-by-round public transcripts and output keys (Section II, Fig. 1, Definition 1). |
| `Papers/arxiv_2105_01350/Protocol.lean` | Transcript/key measurability, reliability/uniformity/strong-secrecy metrics (Eqs. (1)–(3)), quantized SK capacities `quantizedSKCapacity` and `quantizedSKCapacitySet` (Definition 1, Eq. (4)), unquantized-Eve SK capacities (Corollary 1), data-processing monotonicity (`isAchievableQuantizedRate_of_unquantizedEve`), and $n$-letter i.i.d. single-letterization (`condMutualInfoBits_source_eq_mul`). |
| `Papers/arxiv_2105_01350/InteractiveMarkov.lean` | Multi-round interactive Markov monotonicity $I(K_A; K_B \mid F^{2\ell}, Z_q^n) \le n \cdot I(X_q; Y_q \mid Z_q)$ (`SKProtocol.condMutualInfoRVReal_outputKey_le`, `SKProtocol.condMutualInfoBits_outputKey_le`). |
| `Papers/arxiv_2105_01350/SKConverse.lean` | Multi-round interactive SK converse $S^q(w, Q) \le I(X_q; Y_q \mid Z_q)$ (`quantizedSKCapacity_le_condMutualInfoBits`, `quantizedSKCapacitySet_le_sSup_condMutualInfoBits`) via Fano's inequality and unquantized-Eve capacity monotonicity. |
| `Papers/arxiv_2105_01350/ClosedFormMI.lean` | Bit-flip symmetry (`satelliteSingleMeasure_real_quantized_not`) and $Z_q = +w$ reduction (`condMutualInfoBits_single_eq_cond_Zq_true`, Eq. (8) line 1), exact closed-form evaluation of $I(X_q; Y_q \mid Z_q)$ (`condMutualInfoBits_single_eq_expanded`, Eq. (8)), and strict positivity (`condMutualInfoBits_single_pos`). |
| `Papers/arxiv_2105_01350/EntropyExpansion.lean` | Series expansions for $\varepsilon$, $H_b(p)$, and crossover ratios (Eqs. (10)–(14)), uniform quadratic convergence on $(0, M]$ (`uniform_mul_sq_condMutualInfoBits_approx`), and exact $Q \to \infty$ limit (`tendsto_mul_sq_condMutualInfoBits`, Eq. (9)). |
| `Papers/arxiv_2105_01350/MainTheorems.lean` | Complementary error function bounds (`one_sub_erf_le_exp_neg_sq`, `one_sub_erf_sq_sq_le`, Eq. (15)), Gaussian envelope and maximizer $w^* = \sqrt{2}$ (`asympLimit_le_gaussian_envelope`, `gaussian_envelope_le_sqrt_two`, `gaussian_envelope_sqrt_two_approx`, Eq. (16)), sharp uniform bound $\le 1 / (5 Q^2)$ (`quantizedSKCapacitySet_eventually_le_one_div_five_mul_sq`, Eq. (5)), **Theorem 1** (`quantizedSKCapacitySet_isBigO`), **Remark 1** (`quantizedSKCapacity_isBigO`), **Corollary 1** (`unquantizedEveSKCapacitySet_isBigO`), and joint non-vacuity witness (`exists_nondegenerate_satellite_witness`). |

## Key Formalized Results

| Paper Item | Lean Declaration (`Papers.arxiv_2105_01350`) |
| :--- | :--- |
| Section II WLOG scaling & `{-w, +w}` quantizer | `satelliteGeneralSingleMeasure_map_div_eq`, `condMutualInfoBits_general_eq`, `quantize_singleX_eq_mul_sign_ae`, `condMutualInfoBits_bpskVal_eq` |
| Definition 1, Eqs. (1)–(4) (``, ``) | `SKProtocol`, `IsAchievableQuantizedRate`, `quantizedSKCapacity`, `quantizedSKCapacitySet` |
| Theorem 1 (``) | `quantizedSKCapacitySet_isBigO`, `quantizedSKCapacitySet_eventually_bound` |
| Remark 1 | `quantizedSKCapacity_isBigO` |
| Corollary 1 (``) | `unquantizedEveSKCapacitySet_isBigO`, `unquantizedEveSKCapacity_isBigO` |
| Section III SK Converse | `isAchievableQuantizedRate_le_condMutualInfoBits`, `quantizedSKCapacity_le_condMutualInfoBits` |
| Section III, Eq. (5) (``) | `quantizedSKCapacitySet_le_sSup_le_one_div_five_mul_sq`, `quantizedSKCapacitySet_eventually_le_one_div_five_mul_sq` |
| Section III, Eqs. (6)–(7) | `aliceCrossover`, `eveCrossover`, `satelliteSingleMeasure_real_quantized` |
| Section III, Eq. (8) (``) | `condMutualInfoBits_single_eq_cond_Zq_true`, `condMutualInfoBits_single_eq_expanded` |
| Section III, Eq. (9) (``) | `tendsto_mul_sq_condMutualInfoBits`, `uniform_mul_sq_condMutualInfoBits_approx` |
| Section III, Eqs. (10)–(14) (``–``) | `aliceCrossover_sub_isBigO`, `binEntropyBits_sub_quartic_isBigO`, `crossoverSameProb_eq_sub`, `crossoverCondDiff_sub_isBigO`, `crossoverCondSame_sub_isBigO` |
| Section III, Eqs. (15)–(16) (``, ``) | `one_sub_erf_sq_sq_le`, `asympLimit_le_gaussian_envelope`, `gaussian_envelope_le_sqrt_two`, `gaussian_envelope_sqrt_two_approx` |

## Formalization Notes

None.
