# Formalization of arXiv:2105.13678

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, hash-family constructions,
algorithm, and information-theoretic and composable security proofs in *An efficient hybrid hash
based privacy amplification algorithm for quantum key distribution* (`arXiv:2105.13678v2`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`, `Cslib`,
and `CslibFrontier`.

## Source & Attribution

- **Title**: *An efficient hybrid hash based privacy amplification algorithm for quantum key distribution*
- **Author(s)**: Yan Bingze, Li Qiong, Mao Haokun, Chen Nan
- **Copyright**: Copyright © 2021 Yan Bingze, Li Qiong, Mao Haokun, Chen Nan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.13678v2 (`arXiv:2105.13678v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, hash-family universality proofs, Algorithm 1
(MMH-MH), information-theoretic security bounds, composition-security bounds, and the Section 4
block-count parameter inequality (`k ≤ 1 / r`) from compiled `main.tex` (`arXiv:2105.13678v2`).
The empirical CPU throughput benchmarks and QKD finite-size simulation tables/plots in Section 4
(Tables 2, 3, and 6; Figures 1–4) and the informal asymptotic operation comparisons in Table 1 are
experimental/engineering evaluations rather than mathematical theorems and are outside the scope of
formal proof.

## Modules

- `Papers/arxiv_2105_13678.lean`: root export module.
- `Papers/arxiv_2105_13678/EntropyAndHashing.lean`: Appendix A (`δ`-universal hash families),
  Appendix B (collision probability, order-2 Rényi entropy, and `H_Ren(p) ≤ H(p)`), conditional
  collision probability and Rényi entropy, Lemma 1, Lemma 2, Definitions 1–2, and Lemma 3.
- `Papers/arxiv_2105_13678/HashConstructions.lean`: Multi-linear Modular Hashing (MMH, Section 2.1),
  Modular Arithmetic Hashing (MH, Section 2.2), Mersenne modular reduction identities, base-`2^γ`
  block splitting, Algorithm 1 (`mmhMHAlgorithm1`), and `(1 / p + 1 / 2^β)`-universality of MMH-MH.
- `Papers/arxiv_2105_13678/SecurityAnalysis.lean`: Eavesdropping model (Section 3.2.1), Theorem 1
  and mutual-information bounds (Section 3.2.2), composition-security bounds and sharpness lower
  bound (Section 3.2.3), Section 4 parameter constraint, counterexample theorems for source
  discrepancies, and a concrete joint non-vacuity witness.

## Main Definitions and Results

All declarations live in `namespace Papers.arxiv_2105_13678` and reuse canonical discrete
probability, entropy, mutual information, statistical distance, and universal-hashing carriers from
`Cslib` and `CslibFrontier` (`Cslib.Probability.IsUniversalHash`, `IsTwoUniversal`,
`PMF.collisionProbability`, `PMF.entropy`, `PMF.conditionalEntropy`, `PMF.mutualInfo`,
`PMF.dist_uniform_le`, `IsUniversalHash.collisionProbability_le`, and
`uniformOfFintype_map_linearComb`).

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Appendix A (`main.tex:493-498`): `δ`-universal `(D; N, M)` hash family | `IsDeltaUniversalFamily`, `isDeltaUniversalFamily_iff_isUniversalHash` |
| Appendix B (`main.tex:501-507`): `Δ_p`, `H_Ren(p)`, and `H_Ren(p) ≤ H(p)` | `collisionProb`, `renyiEntropy`, `renyiEntropy_le_shannonEntropy` |
| Section 2.1, Eqs. (1)–(2) (`main.tex:171-180`): MMH and `1 / p`-universality | `mmhEval`, `mmh_isDeltaUniversalHash`, `mmh_isTwoUniversal`, `mmh_isUniversalHash` |
| Section 2.2, Eqs. (3)–(4) (`main.tex:183-193`): MH and `1 / 2^β`-universality | `MHKey`, `mhKeyEquiv`, `card_mhKey`, `mhEval`, `mh_isTwoUniversal`, `mh_isUniversalHash` |
| Section 3.1 (`main.tex:223-226`): Mersenne prime reduction | `mersenne`, `mersenne_modEq`, `mersenne_mod_eq_of_lt`, `mersenne_mod_eq_ite`, `mersenne_literal_eq_counterexample` |
| Section 3.1, Algorithm 1 (`main.tex:232-255`): MMH-MH PA algorithm | `splitBlocks`, `splitBlocksEquiv`, `IsValidMMHInput`, `validInputEquiv`, `embedZMod`, `mmhMHEval`, `mmhMHAlgorithm1`, `mmhMH_isUniversalHash`, `mmhMH_mersenne_isUniversalHash` |
| Section 3.2.1, Eq. (5) (`main.tex:267-273`): Eavesdropping model | `eavesdropJoint`, `eavesdropCond`, `eavesdropCond_apply`, `eavesdropCond_collisionProb`, `eavesdrop_condCollisionProb_eq_range`, `eavesdrop_condCollisionProb_le` |
| Section 3.2.2, Lemma 1 (`main.tex:282-285`) | `lemma1_avgCondRenyiEntropy_ge`, `lemma1_condRenyiEntropy_ge` |
| Section 3.2.2, Lemma 2 (`main.tex:291-294`) | `lemma2_comp_isUniversalHash`, `lemma2_comp_uniform`, `lemma2_comp_counting` |
| Section 3.2.2, Theorem 1 (`main.tex:296-302`) | `theorem1_avgCondRenyiEntropy_ge`, `theorem1_condRenyiEntropy_ge`, `theorem1_mmhMH`, `theorem1_literal_counterexample` |
| Section 3.2.2 (`main.tex:280, 304-314`): Mutual information bounds | `mutualInfo_le_entropy_sub_condRenyiEntropy`, `mutualInfo_le_log_card_add`, `mutualInfo_le_card_add`, `mutualInfo_binary_bound`, `mutualInfo_mmhMH_bound`, `mutualInfo_security_coeff_exact`, `mutualInfo_security_coeff_le` |
| Section 3.2.3, Definition 1 (`main.tex:319-323`): Statistical distance | `statisticalDistance`, `statisticalDistance_eq_half_sum` |
| Section 3.2.3, Definition 2 (`main.tex:326-329`): `ε`-security | `IsEpsSecure`, `idealJoint`, `IsJointlyEpsSecure`, `isJointlyEpsSecure_iff_sum` |
| Section 3.2.3, Lemma 3 (`main.tex:335-338`) | `lemma3_statisticalDistance_uniform_le`, `statisticalDistance_idealJoint_le_sqrt` |
| Section 3.2.3 (`main.tex:331, 340-344`): Composition security bounds | `pa_condCollisionProb_le`, `pa_condCollisionProb_binary_le`, `pa_composition_security_general`, `pa_composition_security_binary`, `pa_composition_security_mmhMH`, `pa_composition_security_coeff_exact`, `pa_composition_security_coeff_le`, `uniform_zmod_map_dist_ge`, `composition_security_asymptotic_counterexample` |
| Section 4 (`main.tex:391, 394`): Block-count compression bound | `block_number_le_inv_compression_ratio` |
| Joint non-vacuity witness | `mmhMH_joint_nonvacuity_witness` |

## Formalization Notes

The following statement clarifications and verified discrepancies were identified in `arXiv:2105.13678v2`
(`main.tex`) during formalization; each discrepancy is accompanied by a
compiling Lean witness and sharp corrected theorem under standard Lean axioms.

1. **Mersenne modular reduction formula (`main.tex:224-226`)**: The text states
   `x mod M_γ = ⌊x / 2^γ⌋ + (x mod 2^γ)` as an unqualified equality for `M_γ = 2^γ - 1`. In general,
   the right-hand side can equal or exceed `M_γ` (witnessed for the Mersenne prime `M_2 = 3` and
   `x = 3` by `mersenne_literal_eq_counterexample`, where `3 mod 3 = 0 ≠ 3`). The relation holds
   unconditionally as a congruence modulo `M_γ` (`mersenne_modEq`), as an exact equality whenever
   `⌊x / 2^γ⌋ + (x mod 2^γ) < M_γ` (`mersenne_mod_eq_of_lt`), and with at most one subtraction of
   `M_γ` whenever `x < 2^γ * M_γ` (`mersenne_mod_eq_ite`).

2. **Pointwise vs. average fiber collision probability (`main.tex:301`)**: In the proof of Theorem 1,
   the text asserts `Δ_{p_{x|w}} = |W| / |X|` for all `w ∈ W`. Pointwise, `Δ_{p_w} = 1 / |e⁻¹(w)|`
   (`eavesdropCond_collisionProb`), which differs from `|W| / |X|` whenever `e` has unequal fiber
   sizes (witnessed by `eavesdrop_pointwise_collisionProb_counterexample` on `e : Fin 3 → Fin 2`).
   Averaging over `w = e(x)` yields `Δ(X | W) = |range(e)| / |X| ≤ |W| / |X|` unconditionally
   (`eavesdrop_condCollisionProb_eq_range`, `eavesdrop_condCollisionProb_le`), so all downstream
   bounds hold for arbitrary eavesdropping functions without a balance hypothesis.

3. **Theorem 1 statement (`main.tex:298` vs. `main.tex:301`)**: The displayed statement of Theorem 1
   writes `H_Ren(q_z | u_g, u_h, e_w) ≥ -log₂ (|Z| / |X| + δ_g + δ_h)`, whereas its proof
   (`main.tex:301`) and the immediately following mutual-information inequality (`main.tex:304`)
   use `|W| / |X|`. The literal `|Z| / |X|` inequality fails when Eve learns `x` completely
   (`W = X`, `e = id`) on a valid Mersenne-prime MMH-MH instance (`p = M_2 = 3`, `k = 3`, `α = 2`,
   `β = 1`, where `H_Ren = 0` while `-log₂ (2/27 + 1/3 + 1/2) = -log₂ (49/54) > 0`; witnessed by
   `theorem1_literal_counterexample`). The repaired statement with `|W| / |X|` is proved for both
   average-collision and expected conditional Rényi entropy (`theorem1_avgCondRenyiEntropy_ge`,
   `theorem1_condRenyiEntropy_ge`) and specialized directly to MMH-MH (`theorem1_mmhMH`).

4. **Binary-parameter notation and asymptotic simplification (`main.tex:304-313, 341-344`)**:
   - Line 304 prints `|Z| + log₂ (|W| / |X| + δ_g + δ_h)` rather than `log₂ |Z| + ...` (although
     line 280 states `H(q_z) ≤ log₂ |Z|`). We prove the sharper `log₂ |Z|` bound
     (`mutualInfo_le_log_card_add`) and deduce the weaker `|Z|` bound (`mutualInfo_le_card_add`).
   - Line 306 swaps `|Y| = 2^m` and `|Z| = 2^t` relative to lines 307–311 and 341–344 (where Eve's
     alphabet has size `|W| = 2^t` and the final output has size `|Z| = 2^m`), and line 307 prints
     `2^{m - p}` where its `\vphantom` and line 341 have `2^{m - γ}`. We prove the consistent
     binary-parameter bounds with `|X| = 2^n`, `|W| = 2^t`, `|Z| = 2^m`, `δ_g = 2^{-γ}`, and
     `δ_h = 2^{-m}` (`mutualInfo_binary_bound`, `pa_condCollisionProb_binary_le`,
     `pa_composition_security_binary`), together with exact MMH-MH bounds using `|X| = p^k` and
     `δ_g = 1 / p` (`mutualInfo_mmhMH_bound`, `pa_composition_security_mmhMH`).
   - Lines 310–313 and 342–344 drop the `2^{m - γ}` term under the informal condition `m ≪ γ` when
     `m = n - t - s`, writing `I ≤ 2^{-s} / ln 2` and `ε ≤ 2^{-s/2 - 1}`. We prove both the exact
     bounds retaining `2^{m - γ}` (`mutualInfo_security_coeff_exact`,
     `pa_composition_security_coeff_exact`) and the simplified bounds under the explicit
     non-asymptotic slack `m + t + s + 1 ≤ n` and `m + s + 1 ≤ γ` (`mutualInfo_security_coeff_le`,
     `pa_composition_security_coeff_le`). Furthermore, `uniform_zmod_map_dist_ge` proves that any
     map `Z_p → Z_{2^β}` with `2^β ∤ p` has statistical distance at least `1 / (2 * p)` from
     uniform, and `composition_security_asymptotic_counterexample` shows on `p = M_3 = 7`, `k = 3`,
     `β = 1`, `W = Unit` (`s = 8`) that the actual MMH-MH statistical distance is at least
     `1 / 14 > 1 / 32 = 2^{-8/2 - 1}`, confirming that `γ - m` must grow with `s`.

5. **Algorithm 1 loop bounds and modulus symbol (`main.tex:245, 249`)**: Algorithm 1 prints
   `for i = 0 to k` on line 6 while summing `i = 1` to `k` on line 8, and writes `2^α` in line 9
   where the input keys satisfy `b, c ∈ Z_{2^γ}` (so `α = γ`). The formalization `mmhMHAlgorithm1`
   uses `Fin k` indexing and `α = γ`, matching the prose description and input specification.
