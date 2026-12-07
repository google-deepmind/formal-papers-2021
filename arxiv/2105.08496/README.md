# Combinatorics of Minimal Absent Words for a Sliding Window (`arXiv:2105.08496v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Combinatorics of minimal absent words for a sliding window* (`arXiv:2105.08496v3`, updated 2022-04-15) by Tooru Akagi, Yuki Kuhara, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, and Masayuki Takeda, verified under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`, with zero external axioms or megatheorems).

## Source & Attribution

- **Title**: *Combinatorics of minimal absent words for a sliding window*
- **Author(s)**: Tooru Akagi, Yuki Kuhara, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda
- **Copyright**: Copyright © 2022 Tooru Akagi, Yuki Kuhara, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.08496v3 (`arXiv:2105.08496v3`, updated 2022-04-15); DOI: https://doi.org/10.1016/j.tcs.2022.06.002; *Theoretical Computer Science*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, theorem, corollary, proof argument, and concrete example in the compiled source of `arXiv:2105.08496v3` — including the three background lemmas cited from Crochemore et al. (2020) — is proved from scratch under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General minimal absent word foundation (`PaperLib/Combinatorics/Words/MinimalAbsentWord.lean`)**:
   - Absent words (`List.IsAbsentWord`), minimal absent words (`List.IsMinimalAbsentWord`), the three-condition drop/dropLast characterization, length bound `|w| ≤ |S| + 1`, finite MAW set `List.minimalAbsentWords`, word-reversal symmetry (`List.minimalAbsentWords_reverse`), and injective alphabet-embedding invariance (`List.card_symmDiff_minimalAbsentWords_map_of_injective`).
2. **Right-character extension (`ExtensionBounds.lean`, `ExtensionTightness.lean`, §3.1)**:
   - Unique deleted MAW (`card_deletedMaws_eq_one`, `card_sdiff_subword_succ_right`, Lemma 1).
   - Added MAW partition into Type 1 (`≤ 1`, Lemma 2), Type 2 (`≤ σ_{i,j}`, Lemma 3), and Type 3 (`≤ d - 1` via earliest prefix-ending position `addedType3EndPos`, Lemma 4), yielding `≤ σ_{i,j} + d` added MAWs (Lemma 5) and `≤ σ_{i,j} + d + 1` total MAW changes (Theorem 1).
   - Matching tightness constructions (`exists_tight_extension_of_two_le`, `tight_extension_subword_of_two_le`, `tight_extension_of_three_le_card`, `tight_extension_subword_of_three_le_card`, Theorem 1).
   - Collision bound `|ℳ₁| + |ℳ₂| ≤ σ_{i,j}` when the appended character already occurs in the window (Lemma 6, generalizing `d ≥ 3` to all `d`), unified bound `σ_{i,j+1} + d` (Corollary 1, `card_symmDiff_append_le_succ_alpha`, `card_symmDiff_subword_succ_right_le_next`), fresh-letter tightness (`tight_extension_succ_alpha_of_three_le_card`, `tight_extension_subword_succ_right_next_of_three_le_card`), and the strict `< σ_{i,j+1} + d` refinement when `a ∈ S` and `d ≥ 2` (`card_addedType3_le_sub_two_of_mem`, `card_symmDiff_append_lt_succ_alpha_of_mem`).
3. **Left-character deletion and single-step sliding windows (`SlideBounds.lean`, §3.2)**:
   - Reversal-derived left-deletion upper bound `σ_{i,j} + d + 1` and tightness (Corollary 2).
   - Concrete `4d + 2` (and `6d`) upper bounds, asymptotic `O(d)` bounds, matching `≥ d` (`Ω(d)`) lower bounds, and `Θ(d)` tightness for one shift of a length-`d` window (Theorem 2) as well as for single right-extension and left-deletion (Equation (4), in `BinaryBounds.lean`).
4. **Total changes across a sliding window (`LrsSlideBounds.lean`, `TotalSlideBounds.lean`, §3.3)**:
   - Longest repeating suffix/prefix (`lrsLen`, `lrpLen`) potential-telescoping proof of Crochemore et al.'s `𝒮(T, d) ≤ 8 σ n ∈ O(σ n)` bound (Lemma 7).
   - Matching `Ω(σ(n - d))` lower bounds via alternating words (`σ = 2`) and phase-aligned block words (`σ ≥ 3`) and `Θ(σ n)` tightness when `2 ≤ σ ≤ d` and `n - d ∈ Ω(n)` (Lemma 8).
   - Window-length `O(d(n - d))` upper bound and `(4d - 2)(n - d)` tightness for `σ ≥ d + 1` (Lemma 9).
   - Main total slide theorem `𝒮(T, d) ≤ 8 min{d, σ} n ∈ O(min{d, σ} n)` (for both ambient alphabet size `Fintype.card α` and string alphabet size `T.toFinset.card`) and `Θ(min{d, σ} n)` tightness when `2 ≤ σ` and `n - d ∈ Ω(n)` (Theorem 3; over empty or unary alphabets `σ ≤ 1`, `totalSlideChanges_eq_zero_of_card_le_one` and `totalSlideChanges_eq_zero_of_toFinset_card_le_one` show `𝒮(T, d) = 0`).
5. **Tighter bounds for binary alphabets (`BinaryTypeBounds.lean`, `BinaryBounds.lean`, §4)**:
   - Exact MAW symmetric differences for `d = 1` (Lemma 10), `d = 2` (Lemma 11), unary windows `0^d` and `1^d`, and reduction to windows containing `0` (Lemma 12).
   - Binary Type-3 bound `≤ d - 2` (Lemma 13), Type-1 + Type-2 collision bound `≤ 2` (Corollary 3), slice character-count bounds (Lemma 14, incorporating the section's standing `0 ∈ S` hypothesis from `binary_maw.tex:93–98` for Type 2 and proving Type 3 unconditionally), sharp added-MAW bound `≤ d - 1` (Lemma 15), total bound `≤ d` with tightness on `001^{d-2}` for `d ≥ 3` (Theorem 4), universal `max 3 d` bound and tightness for all `d ≥ 1` (Corollary 4), and general-alphabet transfer for both `Fintype.card α ≤ 2` and `windowAlphaCard ≤ 2` (Equation (6)).
6. **Examples and formalization notes (`Examples.lean`, `Errata.lean`)**:
   - Verified evaluations of all concrete examples and figure witnesses (`abaab`, `cbaaaa`, `cbaaaac`, `abcddd`/`e`, `abcdddd`/`e`, and Figure 4).
   - The `σ_{1,d} = 1, d ≥ 2` parameter boundary inside the proof of Theorem 1 and the Corollary 1 full-alphabet tightness boundary (`σ ≥ 3`, `σ_{i,j} = σ`) are documented below under `## Formalization Notes` with compiling counterexamples in `Papers/arxiv_2105_08496/Errata.lean`.

## Formalization Notes

Below we record two parameter/tightness discrepancies associated with `arXiv:2105.08496`, together with their formalized counterexamples under standard Lean axioms in `Papers/arxiv_2105_08496/Errata.lean` and the corresponding repaired theorems:

1. **Boundary parameter `σ_{1,d} = 1`, `d ≥ 2` inside the tightness proof of Theorem 1 (`maw.tex:166–188`) and the symmetric Corollary 2:**
   - Theorem 1 (`maw.tex:152–158`) itself holds for every alphabet of size $\sigma \ge 3$ and every window length $d \ge 1$. However, inside the proof (`maw.tex:166–188`), the intermediate universal claim asserts that for every $1 \le \sigma_{1,d} \le d$ with $\sigma_{1,d} + 1 \le \sigma$, the string $Z = a_1 \cdots a_{\sigma_{1,d}-1} a_{\sigma_{1,d}}^{d-\sigma_{1,d}+1}$ and character $\alpha = a_{\sigma_{1,d}+1}$ achieve $|\mathsf{MAW}(Z) \bigtriangleup \mathsf{MAW}(Z\alpha)| = \sigma_{1,d} + d + 1$. When $\sigma_{1,d} = 1$ and $d \ge 2$, the term $a_0$ is undefined and every unary string $Z$ of length $d \ge 2$ satisfies $|\mathsf{MAW}(Z) \bigtriangleup \mathsf{MAW}(Z\alpha)| \le 3 < 1 + d + 1$.
   - **Disproofs (`Papers/arxiv_2105_08496/Errata.lean`)**: `Papers.arxiv_2105_08496.erratum_extension_total_unary_counterexample`, `Papers.arxiv_2105_08496.erratum_extension_total_fin3_d2`, and `Papers.arxiv_2105_08496.erratum_extension_total_fin3_d2_witness` (`Z = [0, 0] : List (Fin 3)`, `a = 1`, cardinality `3 < 4`).
   - **Repairs (`ExtensionTightness.lean` and `SlideBounds.lean`)**: `Papers.arxiv_2105_08496.exists_tight_extension_of_two_le` formalizes the witness family for $2 \le \sigma' \le d$, `Papers.arxiv_2105_08496.exists_tight_extension_length_one` handles $d = 1, \sigma' = 1$, and `Papers.arxiv_2105_08496.tight_extension_of_three_le_card` / `Papers.arxiv_2105_08496.tight_extension_subword_of_three_le_card` prove Theorem 1 for all $\sigma \ge 3$ and $d \ge 1$ (with symmetric counterparts for Corollary 2 in `Papers.arxiv_2105_08496.exists_tight_reduction_of_two_le` and `Papers.arxiv_2105_08496.tight_reduction_of_three_le_card`).
2. **Tightness of Corollary 1 (`maw.tex:265–269`; commented out in `arXiv:2105.08496v3`):**
   - In `arXiv:2105.08496v3` (`maw.tex:265–269`), Corollary 1 states the unified upper bound $|\mathsf{MAW}(T[i..j+1]) \bigtriangleup \mathsf{MAW}(T[i..j])| \le \sigma_{i,j+1} + d$, and comments out the earlier preprint clause asserting tightness when $\sigma \ge 3$ and $\sigma_{i,j} = \sigma$.
   - Whenever the appended character already occurs in the window ($a \in S$, equivalently $\sigma_{i,j} = \sigma_{i,j+1}$) and $d \ge 2$, no length-2 word belongs to $\mathcal{M}_3$ (`Papers.arxiv_2105_08496.three_le_length_of_mem_addedType3_of_mem`), so $|\mathcal{M}_3| \le d - 2$ (`Papers.arxiv_2105_08496.card_addedType3_le_sub_two_of_mem`) and therefore $|\mathsf{MAW}(S) \bigtriangleup \mathsf{MAW}(Sa)| \le \sigma_{i,j+1} + d - 1 < \sigma_{i,j+1} + d$ (`Papers.arxiv_2105_08496.card_symmDiff_append_lt_succ_alpha_of_mem`, `Papers.arxiv_2105_08496.card_symmDiff_subword_succ_right_lt_next_of_mem`). In particular, when $\sigma \ge 3$ and $\sigma_{i,j} = \sigma$, necessarily $d \ge 3 \ge 2$ and $a \in S$, so the bound $\sigma_{i,j+1} + d$ is never attained.
   - **Disproofs (`Papers/arxiv_2105_08496/Errata.lean`)**: `Papers.arxiv_2105_08496.erratum_col_extension_total_full_alpha_refutation`, `Papers.arxiv_2105_08496.erratum_col_extension_total_subword_refutation`, and `Papers.arxiv_2105_08496.erratum_col_extension_total_fin3_witness` (`S = [0, 1, 2] : List (Fin 3)`, `a = 0`, cardinality `< 6`).
   - **Fresh-letter tightness (`ExtensionTightness.lean`)**: When $a \notin S$ ($\sigma_{i,j+1} = \sigma_{i,j} + 1$), `Papers.arxiv_2105_08496.tight_extension_succ_alpha_of_three_le_card` and `Papers.arxiv_2105_08496.tight_extension_subword_succ_right_next_of_three_le_card` show that $|\mathsf{MAW}(S) \bigtriangleup \mathsf{MAW}(Sa)| = \sigma_{i,j+1} + d$ is attained for every $\sigma \ge 3$ and $d \ge 1$.

## Module Map

| File | Description |
| :--- | :--- |
| `Papers/arxiv_2105_08496/Defs.lean` | Sliding windows, 1-based slices, Type-1/2/3 MAW sets, and `totalSlideChanges` |
| `Papers/arxiv_2105_08496/ExtensionBounds.lean` | Section 3.1 right-extension upper bounds and collision bound |
| `Papers/arxiv_2105_08496/ExtensionTightness.lean` | Section 3.1 right-extension tightness constructions |
| `Papers/arxiv_2105_08496/SlideBounds.lean` | Section 3.2 left-deletion bounds and single-step `O(d)` / `Θ(d)` slide bounds |
| `Papers/arxiv_2105_08496/LrsSlideBounds.lean` | Longest repeating suffix telescoping (`O(σ n)`) and `Θ(d(n - d))` slide bounds |
| `Papers/arxiv_2105_08496/TotalSlideBounds.lean` | Section 3.3 `O(σ n)` tightness and main `Θ(min{d, σ} n)` total slide bounds |
| `Papers/arxiv_2105_08496/BinaryTypeBounds.lean` | Section 4 `d ∈ {1, 2}`, unary reductions, and binary Type-1/2/3 bounds |
| `Papers/arxiv_2105_08496/BinaryBounds.lean` | Section 4 sharp `max 3 d` binary bounds, tightness, general `σ' ≤ 2` transfer, and `Θ(d)` single-step bounds |
| `Papers/arxiv_2105_08496/Examples.lean` | Concrete paper and figure MAW computations |
| `Papers/arxiv_2105_08496/Errata.lean` | Formalized counterexamples accompanying `## Formalization Notes` |
