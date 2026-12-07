# On the equality of Dedekind sums (`arXiv:2102.06374`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kurt Girstmair's paper *On the equality of Dedekind sums* (`arXiv:2102.06374v2`, submitted `2021-02-12`, updated `2021-02-18`), built directly on rational and modular Dedekind-sum infrastructure and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the equality of Dedekind sums*
- **Author(s)**: Kurt Girstmair
- **Copyright**: Copyright © 2021 Kurt Girstmair (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.06374 (`arXiv:2102.06374v2`); arXiv math.NT (submitted `2021-02-12`, updated `2021-02-18`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

All formal theorems, propositions, lemmas, corollaries, constructions, remarks, and concrete numerical calculations (`b = 77`, `b = 297`, `b = 455`, `b = 253`, and the Remark 2 small-modulus table) in the compiled source (`main.tex`, Sections 1–3) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

- **Proof of Theorem 3 — count of solutions to Eq. (2) (`main.tex:502`, `arXiv:2102.06374v2`)**: After showing that a solution $d \in \{1, \dots, b - 1\}$ to $(c - d)(c d - 1) \equiv 0 \pmod{b}$ has two choices modulo $p_i$ for $1 \le i \le k$ and is uniquely determined ($d \equiv 1 \pmod{p_i}$) for $k + 1 \le i \le r$, line 502 writes $2^r$ for the count of solutions to Eq. (2), whereas two lines later (line 504) the proof states the actual count $2^k$ (matching Theorem 3 at lines 277–285). For $k < r$, the count is $2^k$ rather than $2^r$; `Papers.arxiv_2102_06374.thm3_proof_cong_count_253` in `Papers/arxiv-2102.06374/ConcreteModuli.lean` verifies this explicitly at $k = 1$, $r = 2$, $p_0 = 11$, $p_1 = 23$, $b = 253$, $c = 93$ (solution set $\{93, 185\}$, cardinality $2 = 2^1 \ne 2^2 = 4$), and `Papers.arxiv_2102_06374.theorem3` proves the exact $2^k$ count.

## Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1: `((x))`, `s(c, b)`, `S(c, b)`, suitable sets, `N(c, b)`, `(77, 16, 60)` | `Papers/arxiv-2102.06374/Defs.lean` | `sawtooth`, `dedekindSum`, `normalizedDedekindSum`, `IsSuitablePair`, `equalValueCount`, `equalValueCount_le_two_pow`, `dedekindRec`, `isSuitablePair_77_16_60` |
| Section 2: Proposition 1 (`p1`), Lemma 1 (`l1`), Theorem 1 (`t1`) | `Papers/arxiv-2102.06374/Criterion.lean` | `proposition1`, `lemma1`, `theorem1`, `normalizedDedekindSum_dvd_of_eq` |
| Sections 1 & 3: Theorem 2 (`t2`), infinite sequences, `b = 77` steps `0..4`, Remarks 1–4 | `Papers/arxiv-2102.06374/SuitableSets.lean` | `theorem2`, `theorem2_gcd_gt_one`, `theorem2_dedekindSum_eq`, `theorem2_witness_77`, `IsSuitablePair.inv_right`, `IsSuitablePair.inv_left`, `IsSuitablePair.inv_both`, `suitableRec_isSuitablePair`, `suitableRec_strictMono`, `suitableRec_step_dvd_succ`, `suitableRec_dedekindSum_succ`, `suitableSeqMod`, `suitableSeq_isSuitablePair`, `suitableSeqMod_strictMono`, `suitableSeqStep_dvd_succ`, `suitableSeq_dedekindSum_succ`, `suitableCascade_isSuitablePair`, `suitableCascadeMod_strictMono`, `suitableCascadeStep_dvd_succ`, `example_77_seq`, `remark2_suitable_table` |
| Sections 1 & 3: Theorem 3 (`t3`), Corollary 1 (`c1`), non-vanishing, `N(c, b) = 2^k` | `Papers/arxiv-2102.06374/PrimeFamilies.lean` | `theorem3`, `theorem3_value_ne_zero`, `corollary1`, `theorem3_equalValueCount`, `theorem3_253_witness`, `corollary1_r3_11_19_29_witness` |
| Sections 1 & 3: `r = 3` (`24` suitable sets), square-free parity, general & `r = 3` `2^k` multiplicities | `Papers/arxiv-2102.06374/EqualValueCounts.lean` | `corollary1_r3_twenty_four_suitable_sets`, `corollary1_r3_unordered_twenty_four`, `corollary1_r3_twenty_four_witness`, `equalValueCount_eq_one_or_even`, `equalValueCount_pos_of_isCoprime`, `equalValueCount_r3_gt_one_mem`, `theorem3_equalValueCount_exists`, `equalValueCount_r3_two_four_eight_witnesses` |
| Sections 1 & 3: `b = 297`, `b = 455`, and `b = 253` concrete computations | `Papers/arxiv-2102.06374/ConcreteModuli.lean` | `b297_pos_values_card`, `b297_pos_values_real`, `b297_pos_values_real_card`, `b297_nontrivial_eq_pos_values`, `b297_nontrivial_eq_pos_values_real`, `b297_nontrivial_eq_pos_values_card`, `equalValueCount_32_455`, `equalValueCount_455_ne_eight`, `equalValueCount_455_ne_eight_all`, `thm3_proof_cong_count_253` |
| Umbrella re-export | `Papers/arxiv-2102.06374.lean` | Re-exports `Defs`, `Criterion`, `SuitableSets`, `PrimeFamilies`, `EqualValueCounts`, `ConcreteModuli` |
