# Formalization of `arXiv:2106.04091`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jagannath Bhanja, *"A Note on Sumsets and Restricted Sumsets"*.

## Source & Attribution

- **Title**: *A Note on Sumsets and Restricted Sumsets*
- **Author(s)**: Jagannath Bhanja
- **Copyright**: Copyright © 2021 Jagannath Bhanja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.04091v1 (`arXiv:2106.04091v1`); Journal of Integer Sequences, 24 (2021), Article 21.4.2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, theorems, corollaries, remarks, optimality witnesses, and negative/nonpositive reductions of `main.tex` (`arXiv:2106.04091`) are formalized in `Papers/arxiv-2106.04091/` under `namespace Papers.arxiv_2106_04091`, proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external pillars, and zero open-conjecture hypotheses.

Two source statement discrepancies and one omitted proof step in `arXiv:2106.04091` are verified and repaired in the formalization (see [Formalization Notes](#formalization-notes)):
- **Restricted dilation at $c = 0$ (`main.tex:124`)**: $H\,\hat{}(0 \cdot A) = 0 \cdot H\,\hat{}A$ fails when $H$ contains $2 \le h \le |A|$, witnessed by `setRestrictedSumset_dilate_zero_counterexample`. The true statement holds for all $c \neq 0$ (`setRestrictedSumset_dilate`).
- **Edge exclusion in Theorem 9 (`main.tex:277-281`)**: the inverse characterization fails when $H = \{1, |A| - 1\}$, witnessed by `restricted_sumset_inverse_counterexample` ($A = \{1, 2, 3, 4, 5, 15\}$, $H = \{1, 5\}$). `restricted_sumset_inverse_thm` adds the sharp exclusion $H \neq \{1, |A| - 1\}$.
- **Proof completion for Corollary 10 (`main.tex:333-343`)**: applying the repaired inverse theorem to $A' = A \setminus \{0\}$ leaves $H = \{1, |A| - 2\}$ uncovered; `restricted_sumset_nonneg_pair_edge_lb` establishes $| \{1, k - 2\}\,\hat{}A | \ge 3k - 7 > 2k - 2$ for $k \ge 7$, making `restricted_sumset_inverse_cor` hold without extra restrictions.

Generalizations proved beyond the minimal paper hypotheses:
- `theoremI_direct` holds for all $h \in \mathbb{N}$ (including $h = 0$); `theoremII_direct` holds for all $0 \le h \le |A|$.
- `sumset_thm_lower_bound`, `sumset_neg_lower_bound`, `restricted_sumset_thm_lower_bound`, and `restricted_sumset_neg_lower_bound` drop the positivity hypothesis $0 \notin H$ (`0` is permitted in $H$).
- `sumset_zero_mem_lower_bound` drops the sign hypothesis on $A$, holding for every finite set $A \subseteq \mathbb{Z}$ with $0 \in A$ and nonempty $H \subseteq \mathbb{N}$.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2106.04091.lean` | Top-level public re-export of all paper modules |
| `Papers/arxiv-2106.04091/Defs.lean` | `seqNat`, `seqInt`, `restrictedLowerBound`, `restrictedNonnegLowerBound`, cited Nathanson theorems, dilations, and `c = 0` counterexample |
| `Papers/arxiv-2106.04091/Progressions.lean` | Interval sumsets (`[a, b]`), ordered arithmetic-progression characterizations, and negation helpers |
| `Papers/arxiv-2106.04091/RegularSumset.lean` | Block partition `regPart`, direct/inverse regular-sumset theorems, `0 ∈ A` remark, optimality, negative/nonpositive reductions, and nontrivial witness |
| `Papers/arxiv-2106.04091/RestrictedSumsetDirect.lean` | Prefix partition `restrPart`, direct bounds and optimality for positive, `0 ∈ A`, `[0, r]`, negative, and nonpositive restricted sumsets |
| `Papers/arxiv-2106.04091/RestrictedSumsetInverse.lean` | Counterexample for `H = {1, |A| - 1}`, repaired inverse theorem, `0 ∈ A` edge exclusion and inverse corollary, `[0, r]` inverse corollaries, negative/nonpositive counterparts, and nontrivial witnesses |

## Paper-to-Lean Correspondence

| Compiled Source (`main.tex`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| Theorem 1 (`main.tex:83-89`) | `theoremI_direct`, `theoremI_inverse` | Generalized to $h \ge 0$ (`theoremI_direct`); proved in `PaperLib.Combinatorics.Additive.OrderedSumset.Basic` |
| Theorem 2 (`main.tex:91-97`) | `theoremII_direct`, `theoremII_inverse` | Generalized to $0 \le h \le |A|$ (`theoremII_direct`); proved in `PaperLib.Combinatorics.Additive.OrderedSumset.Restricted` |
| $HA$, $H\,\hat{}A$, $c \cdot A$, $[a, b]$ (`main.tex:100-107`) | `Finset.setSumset`, `Finset.setRestrictedSumset`, `A.image (c * ·)`, `Finset.Icc` | Reused canonical definitions |
| Dilation laws (`main.tex:124`) | `setSumset_dilate`, `setRestrictedSumset_dilate`, `setRestrictedSumset_dilate_zero_counterexample` | `setRestrictedSumset_dilate` requires $c \neq 0$; $c = 0$ counterexample in `README.md#formalization-notes` |
| Theorem 3 (`main.tex:133-161`) | `regPart`, `sumset_thm_lower_bound`, `sumset_thm_optimal` | Generalized to allow $0 \in H$ |
| Remark 4 ($0 \in A$, `main.tex:163-165`) | `setSumset_eq_max'_nsmul_of_zero_mem`, `sumset_zero_mem_lower_bound`, `sumset_nonneg_zero_mem_optimal`, `sumset_nonpos_zero_mem_optimal` | Generalized to arbitrary $A \ni 0$ |
| Theorem 5 (`main.tex:169-201`) | `sumset_inverse_thm`, `sumset_inverse_thm_isArithProgression`, `exists_sumset_inverse_nontrivial_witness` | Faithful; plus nontrivial witness with $1 < \min(A), 1 < \min(H)$ |
| Negative $HA$ cases (`main.tex:119-124`) | `sumset_neg_lower_bound`, `sumset_neg_inverse_thm` | Direct reduction via $-A$ |
| Theorem 6 (`main.tex:206-234`) | `tailPrefix`, `minBotSum`, `maxTopSum`, `restrPart`, `restricted_sumset_thm_lower_bound`, `setRestrictedSumset_eq_biUnion_restrPart_of_card_eq`, `restricted_sumset_thm_optimal` | Generalized to allow $0 \in H$ |
| Corollary 7 (`main.tex:238-257`) | `restricted_sumset_nonneg_cor_step`, `restricted_sumset_nonneg_cor`, `restricted_sumset_nonneg_cor_optimal` | Faithful |
| Corollary 8 (interval `[0, r]` direct, `main.tex:262-272`) | `restricted_sumset_interval_not_mem_zero`, `restricted_sumset_interval_not_mem_zero_optimal`, `restricted_sumset_interval_mem_zero`, `restricted_sumset_interval_mem_zero_optimal` | Faithful |
| Negative/nonpositive $H\,\hat{}A$ direct (`main.tex:119-124`) | `restricted_sumset_neg_lower_bound`, `restricted_sumset_nonpos_zero_mem_lower_bound` | Reduction via $-A$ |
| Theorem 9 (`main.tex:277-330`) | `restricted_sumset_inverse_counterexample`, `restricted_sumset_inverse_thm`, `restricted_sumset_neg_inverse_thm`, `exists_restricted_sumset_inverse_nontrivial_witness` | Discrepancy repaired by adding $H \neq \{1, |A| - 1\}$ |
| Corollary 10 (`main.tex:333-343`) | `restricted_sumset_nonneg_pair_edge_lb`, `restricted_sumset_inverse_cor`, `restricted_sumset_nonpos_inverse_cor`, `exists_restricted_sumset_inverse_cor_nontrivial_witness` | Unconditional via extra $\{1, k - 2\}$ lower bound |
| Corollary 11 (interval `[0, r]` inverse, `main.tex:347-351`) | `restricted_sumset_interval_inverse_not_mem_zero`, `restricted_sumset_interval_inverse_mem_zero` | Faithful |

## Verification

Verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using scoped `lake build`, `lake exe runLinter`, `lake exe module-system`, and `lake exe axioms`.

## Formalization Notes

Source examined: `main.tex` (`arXiv:2106.04091`, Jagannath Bhanja, *"A Note on Sumsets and Restricted Sumsets"*, *Journal of Integer Sequences*, 24 (2021), Article 21.4.2).

### 1. Restricted Dilation Identity at $c = 0$ (`main.tex:124`)

- **Source statement (`arXiv:2106.04091`, Section 1, `main.tex:124`)**:
  The paper asserts $H(c \cdot A) = c \cdot HA$ and $H\,\hat{}(c \cdot A) = c \cdot H\,\hat{}A$ for arbitrary integers $c$.
- **Discrepancy**:
  While $H(c \cdot A) = c \cdot HA$ holds for every $c \in \mathbb{Z}$ (`Papers.arxiv_2106_04091.setSumset_dilate`), the restricted identity $H\,\hat{}(c \cdot A) = c \cdot H\,\hat{}A$ fails at $c = 0$ whenever $H$ contains an integer $h$ with $2 \le h \le |A|$: in that case $0 \cdot A = \{0\}$ has cardinality $1 < h$, so $h\,\hat{}(0 \cdot A) = \emptyset$, whereas $h\,\hat{}A \neq \emptyset$ implies $0 \in 0 \cdot (H\,\hat{}A)$.
- **Counterexample and repair**:
  - `Papers.arxiv_2106_04091.setRestrictedSumset_dilate_zero_counterexample` (`Papers/arxiv-2106.04091/Defs.lean`) witnesses this failure with $H = \{2\}$, $A = \{1, 2\}$, and $c = 0$: $0 \in 0 \cdot (H\,\hat{}A)$ whereas $H\,\hat{}(0 \cdot A) = H\,\hat{}\{0\} = \emptyset$.
  - `Papers.arxiv_2106_04091.setRestrictedSumset_dilate` (`Papers/arxiv-2106.04091/Defs.lean`) establishes $H\,\hat{}(c \cdot A) = c \cdot H\,\hat{}A$ under the sharp hypothesis $c \neq 0$ (which covers the paper's intended negative reductions at $c = -1$).

### 2. Omitted Edge Case $H = \{1, |A| - 1\}$ in Theorem 9 (`main.tex:277-281`)

- **Source statement (`arXiv:2106.04091`, Section 3, Theorem 9, `main.tex:277-281`)**:
  Let $A$ be a set of $k \ge 6$ positive integers and $H = \{h_1 < h_2 < \dots < h_r\}$ be a set of $r \ge 2$ positive integers with $h_r \le k - 1$. The theorem states that if $|H\,\hat{}A| = \sum_{i=1}^r (h_i - h_{i-1})(k - h_i) + r$ (with $h_0 = 0$), then $H = h_1 + [0, r - 1]$ and $A = \min(A) \cdot [1, k]$.
- **Discrepancy**:
  In the proof (`main.tex:289`), when $h_1 = 1$ and $h_2 \ge 3$, Nathanson's inverse theorem for $(h_2 - h_1)\,\hat{}A_2$ on the prefix $A_2 = \{a_1, \dots, a_{k-1}\}$ of size $k - 1$ requires $h_2 - 1 \le |A_2| - 2 = k - 3$, i.e., $h_2 \le k - 2$. When $H = \{1, k - 1\}$ (so $r = 2$, $h_1 = 1$, $h_2 = k - 1$), we have $h_2 - h_1 = k - 2 = |A_2| - 1$, where any subset $A_2$ has $|(k - 2)\,\hat{}A_2| = k - 1 = (k - 2)(1) + 1$ automatically by complement symmetry with $1\,\hat{}A_2 = A_2$, so $A_2$ need not be an arithmetic progression. Consequently, for $H = \{1, k - 1\}$, any set $A = \{a_1, \dots, a_{k-1}, a_k\}$ whose $(k - 1)$-element subset sums stay strictly above $a_k$ attains the minimum cardinality $2k - 1$ without $H$ or $A$ being arithmetic progressions.
- **Counterexample and repair**:
  - `Papers.arxiv_2106_04091.restricted_sumset_inverse_counterexample` (`Papers/arxiv-2106.04091/RestrictedSumsetInverse.lean`) certifies $A = \{1, 2, 3, 4, 5, 15\}$ ($k = 6$) and $H = \{1, 5\}$ ($r = 2$, $h_1 = 1$, $h_2 = 5 \le k - 1$), which satisfy all stated hypotheses of Theorem 9 and attain $|H\,\hat{}A| = |\{1, 2, 3, 4, 5, 15, 25, 26, 27, 28, 29\}| = 11 = \sum_{i=1}^2 (h_i - h_{i-1})(6 - h_i) + 2$, yet $H \neq 1 + [0, 1]$, $A$ is not an arithmetic progression, and $A \neq \min(A) \cdot [1, 6]$.
  - `Papers.arxiv_2106_04091.restricted_sumset_inverse_thm` and its negative counterpart `Papers.arxiv_2106_04091.restricted_sumset_neg_inverse_thm` (`Papers/arxiv-2106.04091/RestrictedSumsetInverse.lean`) add the exact exclusion hypothesis $H \neq \{1, |A| - 1\}$. Note that for `[0, r]` (`r ≥ 2`, `main.tex:347-351`), $H = [1, r]$ cannot equal $\{1, |A| - 1\}$, so `restricted_sumset_interval_inverse_not_mem_zero` holds unchanged.

### 3. Proof Completion for $H = \{1, |A| - 2\}$ in Corollary 10 (`main.tex:333-343`)

- **Context (`arXiv:2106.04091`, Section 3, Corollary 10, `main.tex:333-343`)**:
  The corollary assumes $|A| = k \ge 7$ nonnegative integers with $0 \in A$ and $r \ge 2$ with $h_r \le k - 2$, and deduces $H = h_1 + [0, r - 1]$ and $A = \min(A \setminus \{0\}) \cdot [0, k - 1]$ by applying Theorem 9 to $A' = A \setminus \{0\}$ of size $k - 1$. Because the repaired inverse theorem excludes $H = \{1, |A'| - 1\} = \{1, k - 2\}$, the proof in `main.tex:342` requires an additional argument ruling out $H = \{1, k - 2\}$ when $0 \in A$.
- **Verification**:
  - `Papers.arxiv_2106_04091.restricted_sumset_nonneg_pair_edge_lb` (`Papers/arxiv-2106.04091/RestrictedSumsetInverse.lean`) proves that for every $A \subseteq \mathbb{Z}$ with $|A| \ge 7$, $a \ge 0$ for all $a \in A$, and $0 \in A$, the sets $A \subseteq 1\,\hat{}A$ and $(P\,\hat{}(k - 4)) + a_{k-1} \subseteq (k - 2)\,\hat{}A$ (where $P = \{a_1, \dots, a_{k-2}\}$ and $a_{k-1} = \max A$) are disjoint, giving $|\{1, k - 2\}\,\hat{}A| \ge k + (2k - 7) = 3k - 7 > 2k - 2 = \mathrm{restrictedNonnegLowerBound}(\{1, k - 2\}, k)$.
  - Hence $H = \{1, k - 2\}$ never attains equality in Corollary 10, and both `restricted_sumset_inverse_cor` and `restricted_sumset_nonpos_inverse_cor` remain valid as stated without needing $H \neq \{1, k - 2\}$.
