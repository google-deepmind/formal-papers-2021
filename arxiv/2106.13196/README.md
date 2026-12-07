# A Note on $\overline{2}$-Separable Codes and $B_2$ Codes (`arXiv:2106.13196v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stefano Della Fiore and Marco Dalai, *"A note on $\overline{2}$-separable codes and $B_2$ codes"*, `arXiv:2106.13196v1`.

## Formalization Notes

**Paper**: Stefano Della Fiore and Marco Dalai, *"A note on $\overline{2}$-separable codes and $B_2$ codes"*, `arXiv:2106.13196v1` (https://arxiv.org/abs/2106.13196).

None.

## Source & Attribution

- **Title**: *A note on $\overline{2}$-separable codes and $B_2$ codes*
- **Authors**: Stefano Della Fiore and Marco Dalai (Department of Information Engineering, University of Brescia)
- **Copyright**: Copyright © 2021 Stefano Della Fiore and Marco Dalai (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2106.13196 (`arXiv:2106.13196v1`, submitted 2021-06-24)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided "as-is" and without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2106_13196.lean` and `Papers/arxiv_2106_13196/*.lean`) and companion documentation (`Papers/arxiv_2106_13196/README.md`) are an AI-generated formalization adapted from `arXiv:2106.13196v1`, translating and verifying the paper's definitions, intermediate arguments, and theorems in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Module Map

Let $[0, q - 1] \coloneqq \mathrm{Fin}\, q$ ($q \ge 2$). A $q$-ary block code of length $n$ is modeled canonically as a subset $C_n \subseteq \mathrm{Fin}\, n \to \mathrm{Fin}\, q$ (with `Finset` counterparts), with base-$q$ rate $R_q(C_n) = \frac{1}{n} \log_q |C_n|$.

1. **Section 1 — Combinatorial Code Hierarchy & Classical Rate Bounds** (`PaperLib/InformationTheory/SeparableCode/{Basic,EntropyBound,RateBounds}.lean`):
   - **Definitions**: coordinate descendant symbol sets (`Set.coordDescendant`), descendant boxes (`Set.descendantBox`), $t$-frameproof codes (`Set.IsFrameproofCode` and tuple characterization `Set.isFrameproofCode_iff_tuple`), $\overline{t}$-separable codes (`Set.IsSeparableCode` and $(k, m)$-subcode characterization `Set.isSeparableCode_iff_indexed`), and exact $t$-separable codes (`Set.IsExactSeparableCode`).
   - **Hierarchy & partition bounds**: Blackburn's coordinate-partition bound $|C| \le t q^{\lceil n / t \rceil}$ (`Finset.card_le_mul_pow_ceil_of_isFrameproofCode`) and asymptotic rate bound $\limsup_{n \to \infty} R_q(C_n) \le 1 / t$ (`InformationTheory.limsup_setCodeRate_le_inv_of_isFrameproofCode`), together with the Cheng–Miao implications (`Set.IsFrameproofCode.isSeparableCode`, `Set.IsSeparableCode.isFrameproofCode_sub_one`) and rate bound $\limsup_{n \to \infty} R_q(C_n) \le 1 / (t - 1)$ (`InformationTheory.limsup_setCodeRate_le_inv_sub_one_of_isSeparableCode`).
   - **Prefix-suffix collision entropy engine**: coordinate-tuple Shannon entropy subadditivity (`InformationTheory.pmfShannonEntropyReal_pi_le_sum`), single-exception fiber grouping (`InformationTheory.pmfShannonEntropyReal_grouping_of_injOn_compl`), Gibbs' proof of constrained maximum discrete Shannon entropy under a single-symbol probability lower bound (`InformationTheory.pmfShannonEntropyReal_le_constrainedMaxEntropy`), Cauchy–Schwarz and second-moment collision bounds on same-prefix buckets (`InformationTheory.div_pow_le_sum_sq_card_prefixBucket`, `InformationTheory.card_samePrefixPairs_le_card_mul_suffix_eq`), and the general asymptotic prefix-suffix rate bound (`InformationTheory.limsup_codeRate_le_of_samePrefix_injOn`).

2. **Section 2 — Rate Upper Bound for $q$-ary $\overline{2}$-Separable Codes** (`Papers/arxiv_2106_13196/SeparableBound.lean`):
   - **Collision encoding**: constructs $D = \{(x, y) \in [0, q - 1]^2 : x \ne y\} \cup \{0\}$ of size $q(q - 1) + 1$ (`Papers.arxiv_2106_13196.SeparableCollisionAlphabet`), symbol map $\phi$ (`Papers.arxiv_2106_13196.separableCollisionPhi`), and vector extension $\Phi$ (`Papers.arxiv_2106_13196.separableCollisionMap`), proving off-diagonal injectivity across all same-prefix codeword pairs (`Papers.arxiv_2106_13196.injOn_separableCollisionMap_samePrefixPairs`) and within each prefix bucket (`Papers.arxiv_2106_13196.injOn_separableCollisionMap_prefixBucket`).
   - **Main Theorem (``)**: proves that for every integer $q \ge 2$ and every family $(C_n)_{n \in \mathbb{N}}$ of $q$-ary $\overline{2}$-separable codes (`Papers.arxiv_2106_13196.limsup_div_logb_ncard_le_of_isSeparableCode_two`, `Papers.arxiv_2106_13196.limsup_setCodeRate_le_of_isSeparableCode_two`, `Papers.arxiv_2106_13196.limsup_codeRate_le_of_isSeparableCode_two`),
     $$\limsup_{n \to \infty} \frac{1}{n} \log_q |C_n| \le \frac{2q - 1}{3q - 1},$$
     recovering Lindström's bound $3 / 5$ in the binary case $q = 2$ (`Papers.arxiv_2106_13196.limsup_setCodeRate_le_three_fifths_of_isSeparableCode_two`).

3. **Section 3 — Rate Upper Bound & Positive-Rate Construction for $q$-ary $B_2$ Codes** (`Papers/arxiv_2106_13196/B2Bound.lean`):
   - **$B_2$ codes & integer-difference encoding**: formalizes $q$-ary $B_2$ codes via real coordinatewise sums (`Set.IsB2Code`, `Set.isB2Code_iff_ordered_pairs`) and binary equivalence with $\overline{2}$-separability (`Set.isB2Code_iff_isSeparableCode_two`), defines the $(2q - 1)$-element integer difference alphabet $D = \{-q + 1, \dots, q - 1\}$ (`Papers.arxiv_2106_13196.B2DiffAlphabet`) and suffix difference map $\Phi(w_1, w_2) = w_1 - w_2$ (`Papers.arxiv_2106_13196.b2DiffMap`), and proves off-diagonal same-prefix injectivity (`Papers.arxiv_2106_13196.injOn_b2DiffMap_samePrefixPairs`).
   - **Main Theorem (``)**: proves that for every integer $q \ge 2$ and every family $(C_n)_{n \in \mathbb{N}}$ of $q$-ary $B_2$ codes (`Papers.arxiv_2106_13196.limsup_div_logb_ncard_le_of_isB2Code`, `Papers.arxiv_2106_13196.limsup_setCodeRate_le_of_isB2Code`, `Papers.arxiv_2106_13196.limsup_codeRate_le_of_isB2Code`),
     $$\limsup_{n \to \infty} \frac{1}{n} \log_q |C_n| \le \frac{q + (q - 1) \log_q 2}{2q + (q - 1) \log_q 2},$$
     matching $3 / 5$ at $q = 2$ (`Papers.arxiv_2106_13196.b2RateBound_two`) and lying strictly below $(2q - 1) / (3q - 1)$ for all $q \ge 3$ (`Papers.arxiv_2106_13196.b2RateBound_lt_separable_bound`).
   - **Non-degenerate positive-rate family**: constructs `Papers.arxiv_2106_13196.momentB2Code` of cardinality $q^{\lfloor n / 3 \rfloor}$ for every $q \ge 2$, proving that it is both a $q$-ary $B_2$ code and a $\overline{2}$-separable code with asymptotic rate $1 / 3$ (`Papers.arxiv_2106_13196.isB2Code_momentB2Code`, `Papers.arxiv_2106_13196.isSeparableCode_two_momentB2Code`, `Papers.arxiv_2106_13196.limsup_codeRate_momentB2Code`).
