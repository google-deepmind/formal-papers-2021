# Direct Sum and Partitionability Testing over General Groups (LIPIcs ICALP 2021)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ICALP.2021.33`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrej Bogdanov and Gautam Prakriya,
*Direct Sum and Partitionability Testing over General Groups* (LIPIcs ICALP 2021, Article 33).

## Source & Attribution

- **Title**: *Direct Sum and Partitionability Testing over General Groups*
- **Author(s)**: Andrej Bogdanov and Gautam Prakriya
- **Copyright**: Copyright © Andrej Bogdanov and Gautam Prakriya (retained under CC BY 4.0).
- **Source**: `lipics-icalp-2021-33`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.33; LIPIcs ICALP 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All public declarations live in `namespace Papers.lipics_icalp_2021_33` and are exported via
`Papers/lipics_icalp_2021_33.lean`.

| Paper Statement | Module | Lean Declaration(s) |
|---|---|---|
| Fact 4 (difference-operator characterization of direct sums) | `Basic.lean` | `isDirectSum_iff_diffOpBool_eq_zero`, `isDirectSum_bool_iff_diffOpBool_eq_zero`, `card_ne_of_isDirectSum_bool_ne` |
| Definition 13 & Fact 14 (channel hypercontractivity & tensorization) | `ChannelHypercontractivity.lean` | `Channel`, `IsHypercontractive`, `IsHypercontractive.prod`, `IsHypercontractive.pi` |
| Theorem 15 (BEC hypercontractivity + necessity of `e ≤ 1/2`) | `ChannelHypercontractivity.lean` | `becChannel`, `becChannel_isHypercontractive`, `becChannel_not_hypercontractive_nine_tenths` |
| Fact 16 (channel composition / data processing) | `ChannelHypercontractivity.lean` | `Channel.comp`, `IsHypercontractive.comp` |
| Claim 17 (small-set expansion) | `ChannelHypercontractivity.lean` | `small_set_expansion` |
| Lemma 7 (i–iv) (hypercontractivity of auxiliary Boolean test channels) | `BooleanChannels.lean` | `lemma7_i`, `lemma7_ii`, `lemma7_iii`, `lemma7_iv` |
| Claims 8, 9, 10 (difference identities & strong majority decoding) | `BooleanDirectSum.lean` | `claim8_identity`, `claim9_identity`, `claim10_strong_majority` |
| Lemma 6 (iterative plurality decoding over `{0, 1}^n`) | `BooleanDirectSum.lean` | `lemma6_iterative_decoding`, `boolSoundnessEta` |
| Proposition 5 (4-query direct sum testing over `{0, 1}^n`) | `BooleanDirectSum.lean` | `proposition5_bool_soundness` |
| Product-space `T_{1/2}` spectral gap & noise escape | `NoiseSpectralGap.lean` | `noiseQuad_le_half_sq_add_half_mean_sq`, `noise_escape_set` |
| 99%-regime direct product testing (unconditional, dimension-free) | `DirectProductTesting.lean` | `dpTestRejectProb`, `dpPlurality`, `directProduct_testing_99` |
| Boolean slice restriction & slope direct-product reduction | `DirectSumSlices.lean` | `boolSlice`, `avg_boolRejectProb_slice_le_four_mul`, `slice_slope_dpTest_le` |
| **Theorem 1** (4-query direct sum testing over general domains & abelian groups) | `DirectSum.lean` | `directSumSoundnessConst`, `theorem1_direct_sum` |
| Claim 18 (coarsened direct-sum test rejection bound) | `AdditivePartitionSearch.lean` | `coarseningRejectProb`, `claim18` |
| Claim 19 (block-union difference identity + counterexample) | `AdditivePartitionSearch.lean` | `claim19_general`, `claim19_univ`, `claim19_counterexample` |
| Algorithm 2 & Lemma 20 (binary search for a violating coordinate pair) | `AdditivePartitionSearch.lean` | `violatingPairSearch`, `lemma20_correct`, `lemma20_queries` |
| Algorithm 3 & **Theorem 2** (adaptive `k`-`⊕`-partitionability testing) | `AdditivePartition.lean` | `alg3RejectProb`, `alg3Budget`, `alg3_complete`, `alg3_sound`, `theorem2_additive_partition` |
| Proposition 21 (monotone-tuple influence bound + general counterexample) | `ProductPartition.lean` | `proposition21_lt`, `proposition21_gt`, `proposition21_counterexample` |
| Claims 22–23 & Lemma 24 (`k`-`⊗`-partitionability distance via coordinate influences) | `ProductPartition.lean` | `claim22`, `prodPartitionDist_le_five_mul_sum_coordInf`, `claim23`, `lemma24` |
| Algorithm 4 & **Theorem 3** (non-adaptive `k`-`⊗`-partitionability testing) | `ProductPartitionTest.lean` | `prodPartTestRejectProb`, `prodPartTestQueries`, `algorithm4_complete`, `algorithm4_sound`, `algorithm4_query_bound`, `theorem3` |
| Joint non-vacuity witnesses (intended non-uniform product domain & `ZMod 3`) | `Witnesses.lean` | `witness_theorem1_and_proposition5`, `witness_theorem2_additive_partition`, `witness_theorem3_product_partition`, `witness_theorem15_bec` |

## Formalization Notes

During formal verification we identified four localized technical discrepancies in intermediate
statements of the conference paper. All headline theorems (**Theorem 1**, **Theorem 2**,
**Theorem 3**, and **Proposition 5**) hold unconditionally; for each discrepancy we formalized
both the corrected statement and a compiling Lean witness:

1. **Theorem 15 (`BEC(e)` hypercontractivity requires `e ≤ 1/2`)**:
   In Section 3 of the paper, Theorem 15 states that `BEC(e)` is `(p, q)`-hypercontractive
   whenever `1 < q ≤ p` and `(q - 1) / (p - 1) ≥ 1 - e`, without restricting `e ≤ 1/2`.
   When `e > 1/2`, the inequality can fail even for `p = 2`: `becChannel_not_hypercontractive_nine_tenths`
   in `ChannelHypercontractivity.lean` proves that `BEC(9/10)` is *not* `(2, 11/10)`-hypercontractive
   (evaluated on the indicator of `false`, symmetric to `true`, where the left-hand side exceeds
   the right-hand side).
   Our `becChannel_isHypercontractive` proves the full inequality unconditionally for all
   `0 ≤ e ≤ 1/2`, which covers every application in Lemma 7 (`e ∈ {1/4, 1/3, 1/2}`).
2. **Claim 9 (final term in `D_{φ, f}(π; x, y)`)**:
   In Section 3, the printed definition of `D_{φ, f}(π; x, y)` writes `+ f(x)` in place of
   `+ f(y)`. Replacing the final term with `+ f(y)` yields the exact 16-point identity,
   formalized in `diffOpMixed` and `claim9_identity` (`BooleanDirectSum.lean`).
3. **Claim 19 and Algorithm 2 (recursion argument when `S ∪ T ∪ T' ≠ [n]`)**:
   In Section 4.1, Claim 19 states `D_f(S, T ∪ T'; x, y) = D_f(S, T; x, y) + D_f(S, T'; y, x)`
   for all disjoint `S, T, T'`, and Algorithm 2 recurses on `(S, T''; y, x)`. This identity holds
   when `S ∪ T ∪ T' = univ` (`claim19_univ`), but fails in general when coordinates outside
   `S ∪ T ∪ T'` differ between `x` and `y`; `claim19_counterexample` in
   `AdditivePartitionSearch.lean` exhibits an explicit 4-variable counterexample. The exact
   unconditional identity is
   `diffOp f S (T ∪ T') x y = diffOp f S T x y + diffOp f S T' (mix T y x) y`
   (`claim19_general`), and replacing the recursive argument `x` by `mix T₁ y x` preserves
   logarithmic query complexity (`lemma20_queries` formalizes the bound
   `≤ 4 * (Nat.clog 2 S.card + Nat.clog 2 T.card)` without caching) and yields unconditional
   **Lemma 20** and **Theorem 2**.
4. **Proposition 21 and Lemma 24 (general `k`-tuple influence bound vs. monotone-tuple repair)**:
   In Section 5, Proposition 21 states the general `k`-tuple influence bound
   `Inf(S₁, ..., S_k; f) ≤ ∑_i Inf(i; f_{T_i})` (in Lean: `prodInf` vs. `∑ coordInf`).
   For arbitrary tuples of sets `(S₁, ..., S_k)`, this bound can fail:
   `proposition21_counterexample` in `ProductPartition.lean` exhibits an explicit counterexample
   at `k = 7`, `n = 3` where `prodInf = 13/32 > 12/32 = ∑ coordInf`. Our formalization proves
   the exact bound for nested prefix-monotone and suffix-monotone tuples (`proposition21_lt` and
   `proposition21_gt`), and repairs the proof of **Lemma 24** without relying on the false
   general tuple bound by combining forward/backward monotone hybrids with stopping-time
   plurality decoding (`prodPartitionDist_le_five_mul_sum_coordInf`). This yields a constant
   factor of `1/15` in place of `1/3` in `lemma24` and suffices directly for **Theorem 3**
   (with an explicit constant in the `O((n / ε) (log₂(n / ε) + 2)^2)` query bound).

Finally, note that in Section 1 of the ICALP 2021 conference paper, the non-adaptive
`⊕`-partitionability tester and the query lower bounds are explicitly deferred to the full version
(reference [5]); all theorems proved in the ICALP 2021 paper itself are formalized here.

## Verification

```bash
lake build
lake exe module-system Papers.lipics_icalp_2021_33
lake exe axioms --module Papers.lipics_icalp_2021_33
lake exe runLinter --no-build
```
