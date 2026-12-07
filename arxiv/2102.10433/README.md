# A Novel Key Generation Scheme Using Quaternary PUF Responses and Wiretap Polar Coding

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, lemmas, the main secrecy leakage
bound, and its corollaries from Yonghong Bai and Zhiyuan Yan, *A Novel Key Generation Scheme Using
Quaternary PUF Responses and Wiretap Polar Coding* (`arXiv:2102.10433v2`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Novel Key Generation Scheme Using Quaternary PUF Responses and Wiretap Polar Coding*
- **Author(s)**: Yonghong Bai, Zhiyuan Yan
- **Copyright**: Copyright © 2021 Yonghong Bai, Zhiyuan Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.10433v2 (`arXiv:2102.10433v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers every mathematical claim in Sections III–IV, the Appendix, and the
entropy discussion in Section V of `arXiv:2102.10433v2`, built directly on canonical upstream
carriers: `TauCeti.LinearCode` and MacWilliams duality (`TauCeti.InformationTheory.Coding`),
`Mathlib.InformationTheory.Hamming` (`hammingNorm`), and discrete Shannon entropy / mutual
information (`Cslib.Probability.PMF.{entropy,conditionalEntropy,mutualInfo,pi,uniformOfFintype}`).
The cited external bound (Theorem 1.19 of T. Kløve, *Codes for Error Detection*, World Scientific,
2007) is proved unconditionally from first principles using the MacWilliams identity and dual
separators. Empirical SRAM-PUF Monte Carlo simulations and rough decoder operation counts in
Section V (Tables I–II, `main.tex:407-504`) are experimental comparisons outside the formal proof
scope.

## Module Structure

- `Papers/arxiv_2102_10433.lean`: root umbrella module re-exporting the package.
- `Papers/arxiv_2102_10433/Defs.lean`: quaternary PUF extraction (`extractQuaternary`), additive
  wiretap transition matrices (`wiretapTransitionMatrix`) and stochastic degradation at uniform
  noise, maximum quaternary PUF entropy (`quaternary_entropy_le_two`,
  `quaternary_entropy_eq_two_iff`), symmetric channel error probability (`channelErrorProb`) and
  coset average (`cosetErrorProb`), and the wiretap polar coding scheme (`WiretapPolarCode`,
  `codeC2`, `codeC1`, `jointSecretWiretapPMF`, `secrecyLeakage`, and frozen-vector invariance).
- `Papers/arxiv_2102_10433/CosetWeight.lean`: Lemma 2 (`sum_cosetErrorProb_eq_one`,
  `lemma_equal1`), weight enumerator / weight polynomial bridges, MacWilliams dual representation
  (`card_pow_mul_cosetErrorProb_eq_sum_dual`), exact `q`-coset and quaternary four-coset
  extension identities (`cosetErrorProb_sup_span_singleton`,
  `cosetErrorProb_sup_span_singleton_quaternary`), Kløve's Theorem 1.19
  (`cosetErrorProb_div_le_klove`, `cosetErrorProb_div_le_klove_quaternary`), Lemma 3
  (`sum_cosetErrorProb_mul_logb_div_nonpos`, `lemma_l3`), and Lemma 4
  (`sum_cosetErrorProb_mul_logb_div_le`, `lemma_l4`).
- `Papers/arxiv_2102_10433/SecrecyLeakage.lean`: conditional and marginal output probabilities
  (`wiretapGivenSecretPMF_apply_toReal`, `wiretapGivenSecretPMF_zero_apply_toReal`,
  `conditionalEntropy_jointSecretWiretapPMF`, `wiretapMarginalPMF_apply_toReal`), secrecy leakage
  decomposition (`secrecyLeakage_eq_sum_decomposition`), Theorem 1 (`secrecyLeakage_le_qary`,
  `theorem_secrecyLeakage_bound`), zero-leakage and mask-monotonicity corollaries
  (`secrecyLeakage_eq_zero_of_uniform`, `secrecyLeakage_bound_addMaskIndex_le`), formalization-note
  counterexample (`counterexample_binary_average_formula_quaternary`), and a concrete non-vacuity
  witness over `GF(4) = GaloisField 2 2` (`nonvacuity_wiretapPolarCode_gf4`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2102_10433.*`) |
| :--- | :--- |
| Quaternary PUF extraction (`main.tex:297-304`) | `extractQuaternary`, `uniform_probabilities_of_quartiles` |
| Wiretap transition matrix & degradation (`main.tex:343-352`) | `wiretapTransitionMatrix`, `mul_uniformChannelMatrix_eq_wiretap`, `uniformChannelMatrix_mul_eq_wiretap` |
| Wiretap polar code `C₂ ⊆ C₁` (`main.tex:379-384`) | `WiretapPolarCode`, `WiretapPolarCode.codeC2_le_codeC1` |
| Theorem 1 (`main.tex:386-390`) | `theorem_secrecyLeakage_bound`, `secrecyLeakage_le_qary` |
| Zero leakage at `p₀ = p₁ = p₂ = p₃ = 1/4` (`main.tex:392`) | `secrecyLeakage_bound_uniform_eq_zero`, `secrecyLeakage_eq_zero_of_uniform` |
| Mask-length monotonicity (`main.tex:392`) | `secrecyLeakage_bound_addMaskIndex_le`, `secrecyLeakage_bound_antitone` |
| Quaternary PUF entropy `≤ 2` (`main.tex:445`) | `quaternary_entropy_le_two`, `quaternary_entropy_eq_two_iff` |
| Function `F_C(p₀)` (Eq. `(2)`, `main.tex:541-543`) | `cosetErrorProb`, `cosetErrorProb_quaternary` |
| Eqs. `(3)` and `(4)` (`main.tex:547-548`) | `wiretapGivenSecretPMF_zero_apply_toReal`, `wiretapMarginalPMF_apply_toReal` |
| Lemma 2 (`main.tex:552-559`) | `lemma_equal1`, `sum_cosetErrorProb_eq_one` |
| Decomposition Eq. `(5)` (`main.tex:564-567`) | `secrecyLeakage_eq_sum_decomposition` |
| Kløve Theorem 1.19 (`main.tex:392, 577`) | `cosetErrorProb_div_le_klove_quaternary`, `cosetErrorProb_div_le_klove` |
| Lemma 3 (`main.tex:570-578`) | `lemma_l3`, `sum_cosetErrorProb_mul_logb_div_nonpos` |
| Lemma 4 (`main.tex:584-597`) | `lemma_l4`, `sum_cosetErrorProb_mul_logb_div_le` |

## Formalization Notes

- **Quaternary four-coset extension formula (`main.tex:392`, `arXiv:2102.10433v2`)**: In Section IV
  (`main.tex:392`), while explaining why adding a mask row `g ∉ C₂` reduces the upper bound of
  Theorem 1, the text writes `C₂' = {C₂, g + C₂}` and
  `F_{C₂'}(p₀) = (F_{C₂}(p₀) + F_{g + C₂}(p₀)) / 2`, which is the two-coset average for binary
  codes over `GF(2)`. Over `GF(4)`, adjoining `g ∉ C₂` increases the cardinality of `C₂` by a
  factor of `4` and decomposes `C₂'` into `C₂` together with three proper cosets `a • g - C₂`
  (`a ∈ GF(4)ˣ`), each sharing the same weight distribution and hence the same value
  `F_{g - C₂}(p₀)`. Thus the exact quaternary identity is
  `F_{C₂'}(p₀) = (F_{C₂}(p₀) + 3 * F_{g - C₂}(p₀)) / 4`
  (`Papers.arxiv_2102_10433.cosetErrorProb_sup_span_singleton_quaternary`, generalizing the
  `q`-ary identity `cosetErrorProb_sup_span_singleton`). The monotonicity conclusion stated in
  Section IV, `log₂(4^N F_{C₂'}(p₀)) ≤ log₂(4^N F_{C₂}(p₀))` for `p₀ ∈ [1/4, 1]`, holds (and is
  even tighter under the four-coset average) and is proved in
  `Papers.arxiv_2102_10433.secrecyLeakage_bound_addMaskIndex_le` and
  `Papers.arxiv_2102_10433.secrecyLeakage_bound_antitone`. The literal two-coset intermediate
  equation is refuted over `GF(4)` by
  `Papers.arxiv_2102_10433.counterexample_binary_average_formula_quaternary`, which takes the
  `(2, 1)` repetition code `C = span {(1, 1)} ≤ GF(4)²`, `g = (1, 0) ∉ C`, and `p₀ = 1/2 ∈ (1/4, 1)`,
  where `F_{C'}(1/2) = 1/16` while `(F_C(1/2) + F_{g - C}(1/2)) / 2 = 5/72 ≠ 1/16`.
- **Clarified parameter domain for Lemma 4 (`main.tex:584-588`)**: Lemma 4 is proved
  inside the Appendix under the standing hypothesis `p₀ ∈ [1/4, 1]` of Theorem 1. We state
  `lemma_l4` and `sum_cosetErrorProb_mul_logb_div_le` for `0 < p₀ ≤ 1`, which strictly includes
  `[1/4, 1]` and ensures `F_{C₂}(p₀) > 0` so that the logarithm is always evaluated at a positive
  argument.
- **Matrix multiplication order for uniform stochastic degradation (`main.tex:352`)**: Using the
  standard row-stochastic channel matrix convention `(W_m)_{j, k} = Pr(y = k | x = j)` stated at
  `main.tex:339`, composing `W_m` with the all-`1/4` channel `W₃` gives `W_m * W₃ = W_w` for any
  row-stochastic `W_m` (`mul_uniformChannelMatrix_eq_wiretap`). For any column-stochastic (and in
  particular any doubly stochastic additive-noise) main channel `W_m`, the reversed product
  `W₃ * W_m = W_w` written at `main.tex:352` also holds (`uniformChannelMatrix_mul_eq_wiretap`).
