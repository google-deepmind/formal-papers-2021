# Formalization of *Cryptanalyzing two image encryption algorithms based on a first-order time-delay system* (`arXiv:2109.11718`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Cryptanalyzing two image encryption algorithms based on a first-order time-delay system*
- **Author(s)**: Sheng Liu, Chengqing Li, Qiao Hu
- **Copyright**: Copyright © 2021 Sheng Liu, Chengqing Li, Qiao Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.11718 (`arXiv:2109.11718v1`); DOI: https://doi.org/10.1109/MMUL.2021.3114589
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the algorithms, structural cryptanalytic theorems, combinatorial and
probabilistic success-rate calculations, complexity analyses, and worked `4 × 4` numerical
examples of Sheng Liu, Chengqing Li, and Qiao Hu, *"Cryptanalyzing two image encryption
algorithms based on a first-order time-delay system"* (`arXiv:2109.11718`), in Lean 4
(`v4.36.0`) strictly under standard Lean axioms.

The source paper analyzes two chaos-based 8-bit gray-scale image encryption schemes:

1. **IEATD** (Mannai et al., 2015): discretized first-order time-delay Ikeda system,
   adaptive plain-image-dependent block partitioning `N(k) = N(k-1) + ⌊mean(I^(k-1))⌋`,
   prefix keystream concatenation `Y`, and XOR confusion `I' = I ⊕ Y`.
2. **IEACD** (M. Li et al., 2018): Logistic-map rank permutation `Z`, adaptive confusion,
   crossover index map `u`, two-round crossover diffusion reusing `Z` modulo 256, and final
   inverse-index permutation.

Experimental image-rendering plots (Figures 1–2 and 4–5) and empirical qualitative
descriptions of visual image quality are outside the scope of formal proof; every formal
mathematical definition, algebraic equation, attack procedure, complexity count, probability
formula, State-Mapping Network structural rule, and worked numerical table (`Table 1` and
`Table 2`) is formally proved.

## Module Structure

All declarations live in `namespace Papers.arxiv_2109_11718` and are re-exported by
`Papers/arxiv_2109_11718.lean`:

| Module | Source sections (`main.tex`) | Contents |
| :--- | :--- | :--- |
| `Defs.lean` | §2 (`sec:algorithm`, L169–294), §4.1 (`eq:first`, `eq:second`, L535–548) | 8-bit pixel arithmetic (`BitVec 8`), discretized Ikeda system (`eq:Ikeda`), Logistic map and rank permutation (`eq:Logistic`, `eq:permute1`), adaptive block partitioning (`eq:length`), keystream concatenation, IEATD encryption (`eq:confu`), crossover permutation `u` (`eq:cal-ind`), two-round crossover diffusion (`eq:cdiff1`, `eq:cdiff2`), IEACD encryption (`eq:permute2`), and structural equations `eq:first`, `eq:second`. |
| `IEATD.lean` | §3 (`sec:analysiIEATD`, L295–472) | Weak-key mask decryption (`N₀ ≥ L`), odd-`HW` boundary witness, all-zero periodicity and autocorrelation `R(t)` bounds, sequential equivalent-key decryption (Steps 1–4, `eq:condition`), constant-image monotonicity, `I_255` longest-block analysis and counterexample, `Θ((HW)^2)` autocorrelation complexity, and KPA `N₀` verifier soundness and decryption. |
| `IEACDWeaknesses.lean` | §4.1 (`sec:IEACD:weak`, L481–551) | Finite-precision State-Mapping Network (SMN) structure reusing `CslibFrontier.Foundations.Combinatorics.FunctionalGraph` (weak connectivity, transient depth, unique cycle per component, universal zero self-loop of fixed-point Ikeda maps), deterministic `±1` pixel perturbation invariance, and `P_c = s / HW` (plus refined `(s - 1) / HW` and `256 × 256` bounds). |
| `IEACDAttack.lean` | §4.2 (`ssec:IEACD:recover-z` & §4.2.2, L553–748) | Differential propagation (`eq:attack:first1` corrected + literal-typo counterexample, 3-case `eq:attack:first2`), cipher-differential equations (`eq:attack:diffb`, `eq:attack:diff1`, `eq:attack:diff2`, `eq:hold`, `eq:hold2`, `eq:attack:diff2b`, `eq:ub`), candidate-set soundness for `Z'` and `Z`, `b = 0` non-identifiability and `1 / HW` rate, exact `256 / 65536` and `1 / 256^{M_p}` counting theorems, `P_s` and `0.993 < P_z < 0.9931` (`256 × 256, M_p = 5`), `O(M_p · (HW)^2)` cost, recovery of `I^*`, `{Y(j)}_{j≥1}`, `Y(0) = Y(N₀)`, `N₀`, and `C mod 256`, and full IEACD equivalent-key decryption. |
| `Examples.lean` | §4.2.2 (`table:encryption`, `table:attack`, L750, L782–824) | Exact verification of all rows of Table 1 and Table 2, source-note verification that Table 2's row at L817 is `I_1^*`, and unconditional non-degenerate joint-hypothesis non-vacuity witness. |

## Main Formalized Results

### Section 2: Algorithms and Keystream Reuse (`Defs.lean`)
- `maxBlockLen_eq_max_penult_last`: longest block is `I^(s-2)` or `I^(s-1)` (`main.tex:203, 215`).
- `blockKeystream_prefixSum_add`, `blockKeystream_mem_longest_prefix`: block keystream concatenation and longest-prefix inclusion (`main.tex:213, 216`).
- `rankDescending_injective`, `logisticRankPerm`, `logisticStep_mem_Icc`, `logisticStep_mem_Ioo`: Logistic map invariance and descending-rank permutation `Z` (`main.tex:234–242`).
- `crossoverPerm`, `crossoverIdx_not_injective_of_odd`: bijectivity of `u` for even `HW` and non-injectivity for odd `HW ≥ 3` (`eq:cal-ind`, `main.tex:262–269`).
- `ieacd_eq_first_succ`, `ieacd_eq_first_zero`, `ieacd_eq_second_succ`, `ieacd_eq_second_zero`: keystream-reuse equations `eq:first` and `eq:second` (`main.tex:535–548`).

### Section 3: Cryptanalysis of IEATD (`IEATD.lean`)
- `blockKeystream_eq_of_two_mul_ge`, `ieatd_weak_key_mask_decrypt`: weak-key image-independence and single-mask decryption for even `HW` and `N₀ ≥ HW / 2` (`sec:IEATD:weak-key`, `main.tex:306–309`).
- `blockKeystream_zero_periodic`, `autocorr_abs_le_one`, `autocorrNum_zero_mul`, `autocorr_zero_mul_le_at_N0`: all-zero periodicity and autocorrelation properties (`main.tex:340–346`).
- `ieatdDecryptEquiv_prefix_eq`, `ieatdDecryptEquiv_ieatdEncrypt`: partial and complete sequential decryption under `eq:condition` (`main.tex:352–379`).
- `cpaAutocorrOps_even_closed_form`, `cpaAutocorrOps_quadratic_bounds`: exact inner-loop cost `3 L (L - 1) / 2` and `Θ((HW)^2)` bounds (`main.tex:380`).
- `blockKeystream_adjacent_match`, `kpaVerifyN0_sound`, `extractLongestKeystream_spec`, `kpa_full_decryption`: KPA brute-force `N₀` verifier soundness and equivalent-key decryption (`sec:IEATD:kpa`, `main.tex:389–424`).

### Section 4.1: Three Weaknesses of IEACD (`IEACDWeaknesses.lean`)
- `smnWeaklyConnected_iff_exists_iterate_eq`, `smn_every_node_enters_cycle`, `smn_unique_cycle_per_component`, `smn_evolves_to_component_cycle`: SMN weak connectivity, transient depth, and unique cycle per weakly connected component (reusing `Cslib.FunctionalGraph` from `CslibFrontier.Foundations.Combinatorics.FunctionalGraph`, `main.tex:494–498`).
- `fixedPointIkeda_zero_self_loop`: universal period-1 self-loop at `0` for fixed-point discretized Ikeda maps at every precision `e` (`main.tex:496, 500–502`).
- `nat_add_one_div_ne_iff`, `nat_sub_one_div_ne_iff`, `card_add_one_trigger_remainders`, `blockKeystream_eq_of_add_one_perturbation`, `ieacd_keystream_eq_of_add_one_perturbation`: exact `±1` perturbation invariance (`main.tex:522–527`).
- `keystreamChangeProb_eq`, `keystreamChangeProbRefined_eq`, `keystreamChangeProb_256_bounds`: exact `P_c = s / HW`, refined `(s - 1) / HW`, and `6.103e-4 < 40 / 65536 < 6.104e-4` (`main.tex:526–528`).

### Section 4.2: Chosen-Plaintext Attack on IEACD (`IEACDAttack.lean`)
- `ieacd_eq_attack_first1`, `ieacd_eq_attack_first2_lt`, `ieacd_eq_attack_first2_eq`, `ieacd_eq_attack_first2_gt`: Round-1 differential propagation (`eq:attack:first1`, `eq:attack:first2`, `main.tex:569–589`).
- `ieacd_cipher_diff_succ`, `ieacd_eq_attack_diffb`, `ieacd_eq_attack_diff1`, `ieacd_eq_attack_diff2`, `ieacd_eq_ub`: master differential equations and `I^*` recovery formula (`main.tex:591–651`).
- `mem_candPredAtB`, `mem_candPredBeforeB`, `mem_candSuccAfterB`, `eq_of_mem_of_card_eq_one`, `recoverZ_from_zPrime`: soundness of the three-stage recovery of `Z'` and `Z` (`main.tex:610–667`).
- `b_zero_xor_insufficient_for_modAdd`, `card_bad_index_b_zero`, `bad_index_prob_256_bounds`: `b = 0` failure analysis and `1 / HW` probability (`main.tex:668–677`).
- `card_modAdd_xor_eq`, `card_eq_diffb_solutions`, `card_eq_diff2_solutions`, `card_modAdd_xor_eq_multi`: exact `256 / 65536 = 1 / 256` and `1 / 256^{M_p}` counts (`main.tex:686–690`).
- `probRecoverZ_256_5_bounds`, `ieacdAttackOps_closed_form`: `0.993 < P_z < 0.9931` at `H = W = 256, M_p = 5, s = 40`, and `O(M_p · (HW)^2)` cost (`main.tex:693–699`).
- `recoverIStar_eq`, `recoverKeystreamPos_eq`, `blockKeystream_zero_eq_at_N0`, `kpaVerifyN0IgnoreZero_sound`, `recoverC_eq`, `ieacdDecryptEquiv_ieacdEncrypt`: Section 4.2.2 recovery of `I^*`, `Y`, `N₀`, `C mod 256`, and complete IEACD decryption (`main.tex:701–721`).

### Worked Examples & Non-Vacuity (`Examples.lean`)
- `table1_encryption_verified`, `table2_attack_verified`: machine-checked verification of Tables 1 and 2 (`main.tex:782–824`).
- `nonvacuity_ieacd_cpa_standing_hyps`: unconditional joint-hypothesis non-vacuity on the `4 × 4` example and typical Ikeda parameters (`main.tex:750`).

## Formalization Notes

During formalization of `arXiv:2109.11718` (`main.tex`), four
minor statement and table discrepancies were identified, verified by compiling witnesses under
standard Lean axioms, and paired with the sharp formulations used throughout the formalization:

1. **Index typo in `eq:attack:first1` (`main.tex:573`, `arXiv:2109.11718`)**:
   In the `i = b` branch of `eq:attack:first1`, the source prints `I_{0⊕1}(z'(i - 1))` instead
   of `I_{0⊕1}(z'(i))`. Because `z'` is injective and `z'(b) = a`, `z'(b - 1) ≠ a`, so
   `I_{0⊕1}(z'(b - 1)) = 0`, whereas the LHS equals `I_{0⊕1}(a) ≠ 0`. The authors immediately
   use the intended index `I_{0⊕1}(z'(i))` in `eq:attack:first2` (`main.tex:586`).
   - Compiling counterexample to literal `main.tex:573`: `Papers.arxiv_2109_11718.ieacd_eq_attack_first1_literal_false` (inhabited on the `4 × 4` example in `nonvacuity_ieacd_cpa_standing_hyps`).
   - Sharp repair: `Papers.arxiv_2109_11718.ieacd_eq_attack_first1`.

2. **Parity hypothesis for weak-key bound `N₀ ≥ ⌊HW / 2⌋` (`main.tex:306–307`) and crossover map `u` (`main.tex:262–269`, `arXiv:2109.11718`)**:
   The text states that `N₀ ≥ L = ⌊HW / 2⌋` makes `Y` independent of the plain-image and defines
   `u` in `eq:cal-ind` without explicitly requiring `HW` to be even. When `HW` is even (as in
   standard `4 × 4` and `256 × 256` images), both claims hold identically (`ieatd_weak_key_mask_decrypt`
   and `crossoverPerm`). When `HW` is odd (`HW = 2L + 1 ≥ 3`), `u(1) = L = u(2L)` fails
   injectivity (`crossoverIdx_not_injective_of_odd`), and `N₀ = L` still permits plain-image
   dependence (`ieatd_weak_key_odd_counterexample` at `HW = 5, N₀ = 2`); the sharp general
   weak-key threshold is `2 * N₀ ≥ HW` (`blockKeystream_eq_of_two_mul_ge`).

3. **Condition `eq:condition` (`N(k) ≤ N_{Y^L}`) and the all-255 image `I_255` (`main.tex:348–349, 377–379, 417, 719–721`, `arXiv:2109.11718`)**:
   Because the final block `I^(s-1)` is truncated to the remaining pixel count, `I_255` does not
   universally maximize `maxBlockLen` across all plain-images (nor is `maxBlockLen` universally
   monotone in image brightness). Specifically, `const255_not_always_longest_block` proves that
   at `HW = 264, N₀ = 1`, `I_255` yields partition `[1, 256, 7]` (`s = 3`, max `256`), whereas
   lowering pixel `0` from `255` to `2` gives `[1, 3, 258, 2]` (`s = 4 > 3`, max `258 > 256`).
   Thus the guard `eq:condition` (`maxBlockLen ≤ yL.length`) included in the paper's decryption
   algorithm is genuinely necessary in `ieatdDecryptEquiv_ieatdEncrypt` and
   `ieacdDecryptEquiv_ieacdEncrypt`, while `maxBlockLen_const255_maximal_of_le` proves `I_255`
   is universally maximal whenever `HW ≤ 2 * N₀ + 255` (covering the `4 × 4` example).

4. **Row label `I_0^*` in Table 2 (`table:attack`, `main.tex:817`, `arXiv:2109.11718`)**:
   The row labeled `I_0^*` in Table 2 (`10, 148, 227, 65, 134, 34, 230, 13, 175, 129, 6, 102,
   246, 118, 90, 4`) differs from `I_0^*` in Table 1 (`main.tex:797`, `10, 148, 224, 92, ...`)
   and is in fact `I_1^*` for the `+1`-perturbed plain-image `I_1` (`I_1(7) = I_0(7) + 1 = 2`),
   as formally proved in `Papers.arxiv_2109_11718.table2_Istar_is_perturbed_I1`.
