# *Long twins in random words* (`arXiv:2112.14197v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrzej Dudek, Jarosław Grytczuk, and Andrzej Ruciński,
*Long twins in random words* (`arXiv:2112.14197v3`), built on Mathlib and
`PaperLib.Probability.Concentration.MultiplicativeChernoff`. Every theorem and proof is
verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with all paper-local declarations placed inside `namespace Papers.arxiv_2112_14197`.

## Source & Attribution

- **Title**: *Long twins in random words*
- **Author(s)**: Andrzej Dudek, Jarosław Grytczuk, Andrzej Ruciński
- **Copyright**: Copyright © 2021 Andrzej Dudek, Jarosław Grytczuk, Andrzej Ruciński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.14197 (`arXiv:2112.14197v3`); `arXiv math.CO (2021)`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled TeX scope**: Formalizes all compiled definitions, constructions, lemmas,
  propositions, theorems, remarks, tables, and word examples in `main.tex`
  (`arXiv:2112.14197v3`, lines 1–1000 up to `\end{document}`). Twelve uncompiled lines after
  `\end{document}` (`main.tex:1002–1013`, containing an uncompiled table of $\rho_s$ values) do
  not appear in the compiled paper and are not included.
- **Open questions (Section 5)**: The concluding problems in Section 5 (`main.tex:781–810`) are
  open questions on which no theorem in the paper depends; the Section 5 definitions (`IsShuffleSquare`,
  `IsSquare`) and 12-letter ternary examples (`sec5ShuffleWord`, `sec5SquareWord`) are formalized
  in [TablesAndExamples.lean](Papers/arxiv_2112_14197/TablesAndExamples.lean).
- **Computer-assisted ternary enumeration**: Appendix A computes exact ternary twin counts
  $\lambda_{s,t}$ for $6 \le s \le 14$ using external Maple code. Here those counts are proved
  natively inside Lean's kernel from first principles via a meet-in-the-middle queue-trie and
  SWAR bitmask dynamic program (`TernaryQueue.lean` through `TernaryCount.lean`) with verified
  soundness (`evalAllChunks_eq`), requiring no external oracle.

## Module Map

- [../arxiv_2112_14197.lean](Papers/arxiv_2112_14197/) — Umbrella module re-exporting all 27
  submodules.
- [Defs.lean](Papers/arxiv_2112_14197/Defs.lean) — Deterministic $r$-twins (`IsRTwinFamily`, `HasRTwins`), `maxTwinLen`
  ($t^{(r)}(w)$), `minMaxTwinLen` ($t^{(r)}(n, k)$), concatenation superadditivity, alphabet
  relabeling, pigeonhole bound, length-27/30 witnesses (`ternary27Word`, `quaternary30Word`),
  random word probability models (`binomialWordMeasure`, `uniformWordMeasure`,
  `fixedCountWordMeasure`), conditioning identity, and two-round generation equivalence.
- [TernaryQueue.lean](Papers/arxiv_2112_14197/TernaryQueue.lean) — $S_3$-orbit reduction on left halves, canonical twin
  ordering, and queue-trie DP equivalence (`QTrie`, `qtState`, `hasRTwins_two_iff_canon`).
- [TernaryMeetInMiddle.lean](Papers/arxiv_2112_14197/TernaryMeetInMiddle.lean) — Queue-trie merge characterization for
  `HasRTwins 2 t (u ++ v)` and exact block-count decomposition of `exactTwinCount`.
- [TernaryMaskDP.lean](Papers/arxiv_2112_14197/TernaryMaskDP.lean) — Bit-packed trie and SWAR popcount accumulator for
  exact kernel enumeration over $3^{14}$ ternary words.
- [TernaryMaskTrieStepSoundness.lean](Papers/arxiv_2112_14197/TernaryMaskTrieStepSoundness.lean),
  [TernaryMaskTrieBuildSoundness.lean](Papers/arxiv_2112_14197/TernaryMaskTrieBuildSoundness.lean),
  [TernaryMaskCollectSoundness.lean](Papers/arxiv_2112_14197/TernaryMaskCollectSoundness.lean),
  [TernaryMaskCountSoundness.lean](Papers/arxiv_2112_14197/TernaryMaskCountSoundness.lean) — Step-by-step soundness proof
  (`evalAllChunks_eq`) relating the bit-packed DP to `exactTwinCount`.
- [TernaryCount6to13.lean](Papers/arxiv_2112_14197/TernaryCount6to13.lean),
  [TernaryCount14_0.lean](Papers/arxiv_2112_14197/TernaryCount14_0.lean)–[TernaryCount14_8.lean](Papers/arxiv_2112_14197/TernaryCount14_8.lean),
  [TernaryCount.lean](Papers/arxiv_2112_14197/TernaryCount.lean) — Chunked kernel evaluations certifying every entry of
  Table 3 (`table3_s6`–`table3_s14`, `table_lambda_exact`) and
  $\rho_{14} = \frac{27584397}{66961566} > 0.4119$ (`rho14_eq_and_gt`, `rho14_gt_0411`).
- [TernaryBound.lean](Papers/arxiv_2112_14197/TernaryBound.lean) — Section 2 block-slicing proof of Theorem 1.1 via
  `MultiplicativeChernoff` (`uniformWordMeasure_ternary_block_exp_div_log`,
  `uniformWordMeasure_ternary_block_exp`, `uniformWordMeasure_ternary_block_isLittleO`).
- [Interlacing.lean](Papers/arxiv_2112_14197/Interlacing.lean) — Section 3.1 deterministic interlacing Eq. `(3.1)`
  (`interlacing_bound`, `interlacing_bound_le`) and Lemma 3.1 (`interwining_event_prob`,
  `interwining_asymptotic`, `interwining_isLittleO`, `interwining_linear_isLittleO`).
- [Equivalence.lean](Papers/arxiv_2112_14197/Equivalence.lean) — Section 3.2 Proposition 3.2
  (`uniformWordMeasure_tendsto_of_fixedCount`), Proposition 3.3
  (`fixedCountWordMeasure_compl_tendsto_zero_of_uniform`, `fixedCountWordMeasure_tendsto_of_uniform`),
  Fact 3.5, and Appendix B (`choose_sub_div_choose_isBigO`).
- [StarsAndBars.lean](Papers/arxiv_2112_14197/StarsAndBars.lean) — Stars-and-bars bin decomposition, `s`-provider
  counts, and deterministic twin extension for Section 3.3.
- [Boosting.lean](Papers/arxiv_2112_14197/Boosting.lean) — Section 3.3 Lemma 3.4 (`boosting_lemma`,
  `boosting_round2_uniform`) and Remark 3.7 (`boosting_simpler`, `boosting_simpler_uniform`).
- [TablesAndExamples.lean](Papers/arxiv_2112_14197/TablesAndExamples.lean) — Numerical bounds and enclosures for Table 1
  (`table1_bukhZhou_enclosures`, `table1_paper_enclosures`, crossover threshold `k ≤ 354` in
  `paperR2Bound_gt_bukhZhouR2Bound_iff`) and Table 2 (`piProd`, `bukhZhouGeneralBound`),
  concrete counterexamples and repairs for the three minor typographical discrepancies,
  `simpler_iter_prod_eq_and_gt`, and Section 5 word definitions/examples (`IsShuffleSquare`,
  `IsSquare`, `sec5ShuffleWord`, `sec5SquareWord`).
- [BoostingChain.lean](Papers/arxiv_2112_14197/BoostingChain.lean) — Section 3.3 iterated count-shifting chain
  (`iterated_fixedCount_boost`, `iterated_uniform_boost`), Example 3.8 (`example_375_ternary`,
  `example_375_decenary`, `example_375_decenary_simpler`), Theorem 1.3 (`theorem_main2`,
  `theorem_main2_isLittleO`), and the telescoping deduction of Theorem 1.2 (`piProd_two_eq`,
  `theorem_main1_of_ternary`).
- [MainResults.lean](Papers/arxiv_2112_14197/MainResults.lean) — Top-level statements of Theorem 1.1
  (`theorem_04_exp_div_log`, `theorem_04_exp`, `theorem_04_isLittleO`), Theorem 1.2
  (`theorem_main1`), Theorem 1.3 (`theorem_main2_sub_isLittleO`), and joint standing-hypothesis
  non-vacuity witnesses (`nonvacuity_word_twins_and_measures`, `nonvacuity_boosting_hypotheses`).

## Source Correspondence

| Paper Item | Source Location (`main.tex`, v3) | Formal Declaration (`Papers.arxiv_2112_14197`) |
| --- | --- | --- |
| Theorem 1.1 | `382–384` | `theorem_04_exp_div_log`, `theorem_04_exp`, `theorem_04_isLittleO` |
| Theorem 1.2 | `390–394` | `theorem_main1`, `theorem_main1_of_ternary`, `piProd_two_eq` |
| Table 1 | `397–407` | `bukhZhouR2Bound`, `paperR2Bound`, `paperR2Bound_gt_bukhZhouR2Bound_iff`, `table1_*` |
| Theorem 1.3 | `423–427` | `theorem_main2`, `theorem_main2_isLittleO`, `theorem_main2_sub_isLittleO` |
| Table 2 | `429–439` | `piProd`, `bukhZhouGeneralBound`, `bukhZhouGeneralBound_*`, `piProd_*` |
| Table 3 & $\rho_{14}$ | `449–493`, `875–953` | `table3_s6`–`table3_s14`, `table_lambda_exact`, `rho14_eq_and_gt`, `rho14_gt_0411` |
| Eq. `(3.1)` | `505–507` | `interlacing_bound`, `interlacing_bound_le` |
| Lemma 3.1 | `513–528` | `interwining_event_prob`, `interwining_asymptotic`, `interwining_isLittleO` |
| Proposition 3.2 | `547–559` | `uniformWordMeasure_tendsto_of_fixedCount` |
| Proposition 3.3 | `562–585` | `fixedCountWordMeasure_tendsto_of_uniform`, `fixedCountWordMeasure_compl_tendsto_zero_of_uniform` |
| Lemma 3.4 | `600–714` | `boosting_lemma`, `boosting_round2_uniform` |
| Fact 3.5 & App. B | `609–614`, `955–997` | `choose_sub_div_choose_isBigO` |
| Example 3.6 (27- & 30-letter words) | `632–637` | `ternary27Word[_hasRTwins]`, `quaternary30Word[_hasRTwins]` |
| Remark 3.7 | `716–719` | `boosting_simpler`, `boosting_simpler_uniform` |
| Section 3.3 Eqs. `(3.3)`–`(3.4)` | `722–739` | `eq_3_3_count_shift_repaired`, `iterated_fixedCount_boost`, `iterated_uniform_boost` |
| Example 3.8 | `741–755` | `example_375_ternary`, `example_375_decenary`, `example_375_decenary_simpler` |
| Section 5 examples | `792–806` | `IsShuffleSquare`, `IsSquare`, `sec5ShuffleWord*`, `sec5SquareWord*` |

## Formalization Notes

Below we record three minor typographical discrepancies identified in the compiled LaTeX source
(`main.tex`, `arXiv:2112.14197v3`) together with concrete counterexamples and verified repairs
formalized in `Papers/arxiv_2112_14197/`, as well as one formalization note on the asymptotic
slack factor in Remark 3.7. Every main theorem and downstream result in the paper holds
faithfully under these minor adjustments.

### 1. Table 2 (`main.tex:434`, `arXiv:2112.14197v3`)

- **Compiled statement**: In Table 2, at $(r, k) = (3, 100)$, the Bukh–Zhou asymptotic lower
  bound
  $$B(r, k) = (2r - 1)^{-\bigl(1 + \binom{2r-1}{r}^{-1}\bigr)} \, k^{\binom{2r-1}{r}^{-1}}$$
  is printed as `1.036` (alongside the paper's bound `1.041`).
- **Discrepancy**: For $r = 3$, $2r - 1 = 5$ and $\binom{5}{3} = 10$, so at $k = 100$ the formula
  evaluates to $\frac{1}{5} \cdot 20^{1/10} \approx 0.26986 < 0.27$, rather than `1.036`.
- **Lean counterexample & verified repair** (`Papers.arxiv_2112_14197` in
  [TablesAndExamples.lean](Papers/arxiv_2112_14197/TablesAndExamples.lean)):
  - `Papers.arxiv_2112_14197.erratum_table_r_k_3_100`: proves
    `0.2695 < bukhZhouGeneralBound 3 100 ∧ bukhZhouGeneralBound 3 100 < 0.2705`.
  - `Papers.arxiv_2112_14197.bukhZhouGeneralBound_3_100_lt`: proves
    `bukhZhouGeneralBound 3 100 < 0.27`.
  - `Papers.arxiv_2112_14197.piProd_3_100_bounds`: certifies the paper's own factor
    `1.0405 < piProd 3 100 ∧ piProd 3 100 < 1.0415` (consistent with `1.041`).

### 2. Partial Geometric Sum in Proof of Lemma 3.4 (`main.tex:699`, `arXiv:2112.14197v3`)

- **Compiled statement**: In the proof of Lemma 3.4, the partial sum
  $\sum_{s=1}^p s \kappa^s$ is written as
  $$\frac{\kappa}{(1 - \kappa)^2} - \frac{(1 + (1 - k) p) \kappa^{p+1}}{(1 - \kappa)^2},$$
  with alphabet size $k$ in place of $\kappa$ inside the numerator factor $(1 + (1 - \kappa) p)$.
- **Discrepancy**: Because $k \ge 2$ while $\kappa \in (0, 1)$, substituting $k$ for $\kappa$ yields
  an incorrect closed form (and can even make the subtracted numerator negative).
- **Lean counterexample & verified repair** (`Papers.arxiv_2112_14197` in
  [TablesAndExamples.lean](Papers/arxiv_2112_14197/TablesAndExamples.lean) and [Boosting.lean](Papers/arxiv_2112_14197/Boosting.lean)):
  - `Papers.arxiv_2112_14197.erratum_main_702_counterexample`: concrete disproof at
    $k = 2$, $\kappa = 1/4$, $p = 2$.
  - `Papers.arxiv_2112_14197.sum_mul_pow_eq` and `main_702_repaired_at_quarter`: sharp
    identity with `(1 + (1 - κ) * p)` for all `κ ≠ 1` and `p : ℕ`, used in
    `one_sub_mul_sum_mul_pow_ge` and `boosting_lemma`.

### 3. Count-Shifting Denominator in Section 3.3 (`main.tex:734`, `arXiv:2112.14197v3`)

- **Compiled statement**: In Section 3.3, Eq. `(3.3)`, when passing from a $k$-letter count
  vector $(M_1, \dots, M_k)$ with $M_i = n / k + \omega_i$ ($\sum_{i=1}^k \omega_i = 0$) to a
  $j$-letter prefix summing to $n_j = \sum_{i=1}^j M_i$ ($1 \le j \le k$), the paper writes
  $$M_i = \frac{n_j}{k} + \omega_i^{(j)}, \qquad \omega_i^{(j)} = \omega_i + \frac{1}{j}\sum_{q=j+1}^k \omega_q.$$
- **Discrepancy**: Keeping $k$ instead of $j$ in the denominator $n_j / k$ violates the identity
  for every $j < k$ (for instance, for constant counts $M_i = 100$ at $k = 4, j = 3$, one gets
  $n_3 / 4 + \omega_1^{(3)} = 75 \ne 100$).
- **Lean counterexample & verified repair** (`Papers.arxiv_2112_14197` in
  [TablesAndExamples.lean](Papers/arxiv_2112_14197/TablesAndExamples.lean) and [BoostingChain.lean](Papers/arxiv_2112_14197/BoostingChain.lean)):
  - `Papers.arxiv_2112_14197.erratum_eq_3_3_counterexample`: explicit counterexample at
    $k = 4$, $j = 3$, $M = (100, 100, 100, 100)$.
  - `Papers.arxiv_2112_14197.eq_3_3_count_shift_repaired`: verified identity with `n_j / j` and
    `∑ i : Fin j, w_j i = 0`, used throughout `BoostingChain.lean` to derive Theorem 1.2 and
    Theorem 1.3.

### 4. Asymptotic Slack Factor in Remark 3.7 (`main.tex:716–719`, `arXiv:2112.14197v3`)

- **Compiled statement**: Remark 3.7 states a single-variable variant of Lemma 3.4 using the
  count $X$ of $r$-tuples of bins with no bin empty, writing
  $$t^{(r)}(W(N; M_1, \dots, M_k, M_{k+1})) \ge \left(1 + \frac{1}{(k+1)^r}\right) \frac{\lambda k}{k+1} N$$
  without a $(1 - o(1))$ factor.
- **Formalization note**: In the single-variable Chebyshev concentration proof, both the
  concentration deviation of $X$ around $\mathbb{E}[X]$ and the ratio
  $n / N = \frac{k}{k+1}(1 + O(1/\sqrt{n}))$ introduce a $(1 - o(1))$ factor (as in Lemma 3.4).
  Accordingly, the formalization retains an explicit $(1 - o(1))$ / $(1 - \varepsilon)$ factor.
- **Lean formalization** (`Papers.arxiv_2112_14197` in [Boosting.lean](Papers/arxiv_2112_14197/Boosting.lean) and
  [BoostingChain.lean](Papers/arxiv_2112_14197/BoostingChain.lean)):
  - `Papers.arxiv_2112_14197.boosting_simpler` and
    `Papers.arxiv_2112_14197.boosting_simpler_uniform` prove the single-variable bound with the
    explicit $(1 - o(1))$ / $(1 - \varepsilon)$ factor. This non-headline remark is not used in
    the proofs of Theorems 1.1–1.3, and the numerical comparison `1.337 (n / 10)` in Example 3.8
    is still certified without slack in `example_375_decenary_simpler`.
