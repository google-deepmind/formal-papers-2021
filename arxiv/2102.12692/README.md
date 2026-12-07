# New Identities for the Shannon Function and Applications (`arXiv:2102.12692v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aiden A. Bruen, *New identities for the Shannon function and
applications* (titled *New identities for the Shannon-Wiener entropy function with
applications* in the LaTeX body), [`arXiv:2102.12692v1`](https://arxiv.org/abs/2102.12692).

## Source & Attribution

- **Title**: *New identities for the Shannon function and applications*
- **Author(s)**: Aiden A Bruen
- **Copyright**: Copyright © 2021 Aiden A Bruen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.12692 (`arXiv:2102.12692v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Carriers

- **Namespace & carriers**: All declarations live in `namespace Papers.arxiv_2102_12692` and
  build on canonical binary entropy, Shannon/conditional entropy, mutual information,
  discrete memoryless channels, and binary linear codes from `Mathlib`, `TauCeti`, and
  `PaperLib`. Every theorem in `Papers/arxiv_2102_12692.lean` and its 10 submodules is
  proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
  `sorry`s.
- **Source correspondence**: All sections (Sections 1–7, including Theorem 2.1,
  Section 3A–C, Theorem 3.1, Lemma 4.2, the block-size 2, block-size 3, and general $n$-block
  identities, the Section 5 product-channel and entropy addition formulas, the iterated dyadic
  series expansion, and Section 6 secret-key distillation, capacity upper bound, and linear-code
  hash reconciliation) are formalized. Minor statement discrepancies and precision refinements in
  `arXiv:2102.12692v1` (Theorem 3.1(b), the Section 6 linear-code error-detection vs. unique
  syndrome error-correction distinction, and Concluding Remarks item 2) are documented collegially
  under `## Formalization Notes` below.

## Formalization Notes

1. **Typographical transposition in Theorem 3.1(b) (`BruenNewIdentities.tex`, lines 401–414, `arXiv:2102.12692v1`):**
   Under the hypothesis $H(\mathbf{Z} \mid \mathbf{X}, \mathbf{Y}) = 0$, the printed statement of
   Theorem 3.1(b) gives
   $H(\mathbf{X} \mid \mathbf{Y}) = H(\mathbf{X} \mid \mathbf{Y}, \mathbf{Z}) + H(\mathbf{Y} \mid \mathbf{Z})$,
   whereas the proof immediately following (line 433) and Section 4, Equation (4.1)
   (lines 450–452) derive and apply
   $H(\mathbf{X} \mid \mathbf{Y}) = H(\mathbf{X} \mid \mathbf{Y}, \mathbf{Z}) + H(\mathbf{Z} \mid \mathbf{Y})$.
   On a fair binary space with $\mathbf{X} \equiv 0$, $\mathbf{Z} \equiv 0$, and $\mathbf{Y} = \mathrm{id}$,
   one has $H(\mathbf{Z} \mid \mathbf{X}, \mathbf{Y}) = 0$ and $H(\mathbf{X} \mid \mathbf{Y}) = 0$,
   whereas $H(\mathbf{X} \mid \mathbf{Y}, \mathbf{Z}) + H(\mathbf{Y} \mid \mathbf{Z}) = 0 + 1 = 1$.
   - Counterexample: `Papers.arxiv_2102_12692.erratum_theorem_zxy_b_counterexample` (`ErrataCounterexamples.lean`).
   - Repaired theorem: `Papers.arxiv_2102_12692.condEntropyRVBits_eq_add_of_cond_eq_zero` (`EntropyPrelims.lean`).

2. **Linear-code error detection vs. unique syndrome error correction in Section 6 (`BruenNewIdentities.tex`, lines 860–868, `arXiv:2102.12692v1`):**
   Section 6 informally states that error correction ensures a common secret key whenever the
   Hamming distance between Alice's and Bob's keys is strictly less than the minimum distance
   $d_{\min}(C^\perp)$ of the dual code $C^\perp$. Precisely, the strict bound
   $\mathrm{hammingDist}(k_A, k_B) < d_{\min}(C^\perp)$ certifies *hash-equality error detection*
   (matching linear-code hashes imply $k_A - k_B \in C^\perp$, forcing $k_A = k_B$), whereas
   *unique syndrome error correction* of up to $t$ bit errors requires the packing bound
   $2t + 1 \le d_{\min}(C^\perp)$ together with $\mathrm{hammingDist}(k_A, k_B) \le t$.
   The formalization cleanly separates both guarantees:
   - Hash-equality error detection: `Papers.arxiv_2102_12692.linearCode_reconcile_eq_of_hammingDist_lt_dualMinDist` (`NumericalAndLinearCodeApps.lean`).
   - Unique syndrome error correction: `Papers.arxiv_2102_12692.linearCode_syndrome_unique_correction_of_dualMinDist` (`NumericalAndLinearCodeApps.lean`).

3. **Direction of the rational inequality in Concluding Remarks, item 2 (`BruenNewIdentities.tex`, lines 894–900, `arXiv:2102.12692v1`):**
   Discussing interpolation of $h(p)$ when $p$ is close to $1$, item 2 remarks that
   Equation (4.3) may help "since $\frac{p^2}{p^2+q^2}$ is less than $p$".
   For $q = 1 - p$ and $p \in (0, 1)$,
   $\frac{p^2}{p^2 + q^2} - p = \frac{p q (2 p - 1)}{p^2 + q^2}$,
   so $\frac{p^2}{p^2 + q^2} < p$ holds iff $p \in (0, 1/2)$, whereas for $p \in (1/2, 1)$
   (including the paper's Section 6 example $p = 0.7$, where $\frac{p^2}{p^2+q^2} = \frac{49}{58} \approx 0.845 > 0.7$),
   one has $\frac{p^2}{p^2 + q^2} > p$, while the complementary argument satisfies
   $\frac{q^2}{p^2 + q^2} < q$ and $p^2 + q^2 < p$.
   - Counterexample: `Papers.arxiv_2102_12692.erratum_remark2_counterexample` (`ErrataCounterexamples.lean`).
   - Sharp characterization: `Papers.arxiv_2102_12692.remark2_sharp_inequalities` (`ErrataCounterexamples.lean`).

## Module Map

- [`Papers/arxiv_2102_12692.lean`](Papers/arxiv_2102_12692/) — root module exporting the full
  formalization.
- [`EntropyPrelims.lean`](Papers/arxiv_2102_12692/EntropyPrelims.lean) — base-2 random-variable and vector entropies
  (`shannonEntropyRVBits`, `condEntropyRVBits`, `vecEntropyBits`), Section 3A–C chain rules and
  grouping axiom (`vecEntropyBits_grouping`, `vecEntropyBits_grouping_singleton_left`), and
  Theorem 3.1(a) and repaired (b) (`condEntropyRVBits_pair_eq_of_cond_eq_zero`,
  `condEntropyRVBits_eq_add_of_cond_eq_zero`).
- [`BinarySymmetricChannel.lean`](Papers/arxiv_2102_12692/BinarySymmetricChannel.lean) — Section 2 BSC matrices and
  $n$-fold parallel extensions (`bscChannel`, `bscMatrix`, `bscSecondExtMatrix`,
  `productChannel`, `inhomogBscExtend`), Theorem 2.1(a)–(d) (`bsc_extension_entropies_and_capacity`),
  Section 2 $n = 2$ example (`bsc_two_example`), and the Section 5 inhomogeneous product-channel
  theorem (`inhomogBsc_extension_entropies_and_capacity`).
- [`BlockParityIdentities.lean`](Papers/arxiv_2102_12692/BlockParityIdentities.lean) — binary parity and Hamming
  distance helpers (`boolVecParity`, `hammingDiffSet`), Lemma 4.2
  (`condEntropyRVBits_boolVecParity_eq_zero`), the Section 5 $n$-variable addition formula
  (`inhomogBsc_parity_addition_formula`), and the Section 4 size-2 block identity
  (`first_new_identity`, `first_new_identity_real`, `first_new_identity_capacity`).
- [`BlockThreeAndGeneralIdentities.lean`](Papers/arxiv_2102_12692/BlockThreeAndGeneralIdentities.lean) — Section 4
  block-size 3 identity (`second_new_identity_block3` via `block3_branch_entropy`), general
  $n$-block parity identity (`bscEvenErrorProb`, `bscOddErrorProb`,
  `bsc_general_block_parity_identity`), and Abstract/Section 4 grouped and binary-entropy
  decompositions (`vecEntropyBits_eq_sum_qaryEntropyBase`, `logb_two_nat_eq_sum_qaryEntropyBase`,
  `bsc_general_block_grouped_identity`, `bsc_general_block_binary_entropy_decomp`).
- [`AdditionAndDyadicSeries.lean`](Papers/arxiv_2102_12692/AdditionAndDyadicSeries.lean) — Section 5 two-variable
  addition formula (`qaryEntropyBase_two_add_formula`) and Section 1 iterated dyadic series
  (`qaryEntropyBase_two_dyadic_partial_sum`, `hasSum_qaryEntropyBase_two_dyadic`).
- [`ParityExchangeDistillation.lean`](Papers/arxiv_2102_12692/ParityExchangeDistillation.lean) — Section 6 block-size 2
  and general sub-block size $s \ge 2$ parity-exchange secret-key distillation
  (`bsc2t_blockPair_pi`, `bsc2t_blockParityAgree_prob`,
  `bsc2t_cond_topBitAgree_given_parityAgree`, `bsc2t_cond_keptBits_given_parityAgreeSet`,
  `bsc2t_expected_kept_and_discarded`, `parityDistill_prob_strictMono`,
  `bscBlock_parityAgree_prob`, `bscBlock_cond_topBitAgree_given_parityAgree`,
  `bscBlock_distill_prob_strictMono`) and exact wastage identity (`parityExchangeWastage`,
  `parityExchange_wastage_identity`, `parityExchangeWastage_nonneg`).
- [`PublicDiscussionCapacity.lean`](Papers/arxiv_2102_12692/PublicDiscussionCapacity.lean) — interactive public
  discussion protocols (`PublicDiscussion`), data-processing inequality
  (`condMutualInfoRVReal_publicDiscussion_le`), Shannon secret-key capacity bounds
  (`secretKey_length_le_bsc_capacity`, `secretKey_length_le_bsc_capacity_of_ae`), and
  noiseless-channel non-vacuity witness (`exists_secretKey_protocol_noiseless_witness`).
- [`NumericalAndLinearCodeApps.lean`](Papers/arxiv_2102_12692/NumericalAndLinearCodeApps.lean) — Section 6 numerical
  evaluation for $n = 100, p = 0.7$ (`cryptography_example_n100_p07`,
  `secretKey_length_le_eleven_of_n100_p07`) and dual-minimum-distance linear-code hash and
  syndrome reconciliation (`linearCode_hash_sub_mem_euclideanDual`,
  `linearCode_reconcile_eq_of_hammingDist_lt_dualMinDist`,
  `linearCode_syndrome_unique_correction_of_dualMinDist`).
- [`SecretKeyDistillationWitness.lean`](Papers/arxiv_2102_12692/SecretKeyDistillationWitness.lean) — BSC Chernoff
  tail bound and explicit non-vacuous $k = 1$ interactive secret-key witness at $n = 100,
  p = 0.7$ (`exists_secretKey_protocol_n100_p07_witness`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2102_12692/ErrataCounterexamples.lean) — compiling counterexamples and
  sharp repairs (`erratum_theorem_zxy_b_counterexample`, `erratum_remark2_counterexample`,
  `remark2_sharp_inequalities`).
