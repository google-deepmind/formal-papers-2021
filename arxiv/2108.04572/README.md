# Formalization of *"A Note on Squares in Binary Words"* (`arXiv:2108.04572`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tero Harju, *"A Note on Squares in Binary Words"* (`arXiv:2108.04572`), covering all compiled definitions, lemmas, theorems, and constructions (`Overlap2021.tex`, lines `1–452`; post-`\end{document}` notes at lines `453–1211` are excluded). All proofs verify **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or open conjectures.

Three minor statement discrepancies in the source preprint (each repaired without affecting the main theorems) are proved via concrete counterexamples and sharpest repairs in the Lean modules and documented in [Formalization Notes](#formalization-notes):
1. Harju–Kärki Theorem 4 (`Overlap2021.tex:143–148`) fails at `n = 4` (`min M(w) = 1 > 0 = ⌈4/2⌉ - 2`) and holds sharply for `n = 3` and `n ≥ 5`.
2. Lemma `` (`Overlap2021.tex:162–166`) omits `|x| ≤ |w|` (counterexample `x = 0010, w = 01`); all applications in the paper satisfy `|x| ≤ |w|`.
3. The remark following Theorem `` (`Overlap2021.tex:371–373`) states that `M(w) = ⌈|w|/2⌉ + 1` occurs only for odd lengths, whereas `w = 00110011` (`|w| = 8`) is overlap-free with `M(w) = 5 = ⌈8/2⌉ + 1`. The linear bound `2 * M(w) = |w| + 3` does force odd length, and even lengths satisfy `2 * M(w) ≤ |w| + 2`.

## Source & Attribution

- **Title**: *A Note on Squares in Binary Words*
- **Author(s)**: Tero Harju
- **Copyright**: Copyright © 2021 Tero Harju (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.04572 (`arXiv:2108.04572v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Paper Modules (`Papers/arxiv-2108.04572`)

- [Papers/arxiv_2108_04572.lean](Papers/arxiv_2108_04572/) (`Papers.arxiv_2108_04572`): Root export module.
- [Defs.lean](Papers/arxiv_2108_04572/Defs.lean): Prefix-special (`001001`, `110110`) and suffix-special (`100100`, `011011`) binary words with boundary-only occurrence lemmas, canonical Thue–Morse factors `alphaWord n` (`α_n`), and extremal words `wStar n` (`w_n = 00 α_n ᾱ_n`).
- [MinCentres.lean](Papers/arxiv_2108_04572/MinCentres.lean):
  - Unbordered square frames and `squareCentreCount` (`unbordered_square_frames_count`, `existsUnique_unbordered_square_at`).
  - Unary maximum `M(0^n) = n - 1` (`unary_squareCentreCount`, `isGreatest_squareCentreCount`).
  - Repaired Harju–Kärki Theorem 4 (`harju_karki_lower_bound`, `harju_karki_attainment`, `harju_karki_theorem4_repaired`) alongside the `n = 4` counterexample (`one_le_squareCentreCount_of_length_four`, `not_harju_karki_at_four`) and non-vacuity check (`harju_karki_nonvacuity`).
  - Overlap-extension lemma (`isOverlapFree_append_stripSuffix`, `isOverlapFree_append_self_of_lcs_nil`) for `|x| ≤ |w|` and its `|x| > |w|` counterexample (`lemma_squares_counterexample_gt`).
  - Pansiot's characterization of unbordered squares in Thue–Morse (`pansiot_unbordered_squares_thueMorse`), absence of consecutive centres (`not_consec_squareCentres_thueMorse_slice`), and even-length even-start Thue–Morse counts (`lemma_TM_even`).
- [UpperBound.lean](Papers/arxiv_2108_04572/UpperBound.lean):
  - Structural lemmas for consecutive square centres: Claim 1 (`claim1_consec_square_suffix`), Claim 2 (`claim2_consec_square_eq`), and symmetric Case (B) (`caseB_consec_square_eq`).
  - Theorem `` (`two_mul_squareCentreCount_le_add_three`, `upper_bound_squareCentreCount`), even-length bound (`two_mul_squareCentreCount_le_add_two_of_even`), odd-length necessity (`odd_length_of_two_mul_squareCentreCount_eq_add_three`), and the even-length ceiling witness `00110011` (`exists_even_overlapFree_squareCentreCount_eq_ceil_add_one`).
- [MainFamily.lean](Papers/arxiv_2108_04572/MainFamily.lean):
  - Suffix identities and Thue–Morse conjugate shift `1001 ++ μ(α_n) = α_{n+1} ++ 1001` (`expandWord_thueMorseMorphism_alphaWord_append`).
  - Inductive overlap-freeness of `α_n α_n`, `0 α_n ᾱ_n`, and `wStar n` (`isOverlapFree_alphaWord_append_self`, `isOverlapFree_wStar`).
  - Exact square-centre count (`squareCentreCount_wStar`, `two_mul_squareCentreCount_wStar`) and infinitude of overlap-free binary words attaining `2 * M(w) = |w| + 3` (`exists_ge_length_isOverlapFree_two_mul_squareCentreCount_eq`, `infinite_overlapFree_max_squareCentreCount`).

### Shared Combinatorics Modules (`PaperLib/Combinatorics/Words/`)

- [OverlapSuffix.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/OverlapSuffix.lean): Overlap-freeness, longest common prefix/suffix (`length_longestCommonPrefix_eq_commonPrefixLength`), `stripSuffix`, the overlap-extension lemma, and overlap-freeness under the canonical Thue–Morse morphism `TauCeti.thueMorseMorphism.expandWord`.
- [SquareCentre.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/SquareCentre.lean): `IsSquareAt`, `IsSquareCentre`, `squareCentres`, `squareCentreCount`, telescoping consecutive-centre upper bound, unique unbordered square frames, and Thue–Morse square characterization.

## Formalization Notes

All discrepancies below appear in the compiled LaTeX source `Overlap2021.tex` (for `arXiv:2108.04572`). Each discrepancy is local and repairable, does not affect the main upper bound or infinite-family theorem, and has been verified with explicit counterexamples and repaired theorems under standard Lean axioms.

### 1. Harju–Kärki Theorem 4 fails at length `n = 4` (`Overlap2021.tex:143–148`)

- **Compiled statement**: Referring to Harju and Kärki (2011, Theorem 4), the text states that for binary words of length `n ≥ 3`, `min_{|w|=n} M(w) = ⌈n/2⌉ - 2`.
- **Discrepancy**: At `n = 4`, the formula evaluates to `⌈4/2⌉ - 2 = 0`, whereas every binary word `w` of length `4` contains at least one square (and hence `M(w) ≥ 1`). The minimum over all `16` binary words of length `4` is `1`, attained for instance by `0100`.
- **Lean verification and repair**:
  - `Papers.arxiv_2108_04572.one_le_squareCentreCount_of_length_four` proves `1 ≤ w.squareCentreCount` for every `w : List Bool` with `w.length = 4`.
  - `Papers.arxiv_2108_04572.exists_length_four_squareCentreCount_eq_one` exhibits `0100` with `squareCentreCount = 1`.
  - `Papers.arxiv_2108_04572.not_harju_karki_at_four` refutes the equality at `n = 4`.
  - `Papers.arxiv_2108_04572.harju_karki_theorem4_repaired` proves the exact repaired characterization `IsLeast {m | ∃ w : List Bool, w.length = n ∧ w.squareCentreCount = m} ((n + 1) / 2 - 2)` for every `n = 3 ∨ 5 ≤ n` (backed by `harju_karki_lower_bound` and `harju_karki_attainment`).

### 2. Overlap-extension Lemma (``, `Overlap2021.tex:162–166`) omits `|x| ≤ |w|`

- **Compiled statement**: Lemma `` states that if `s` is the longest common suffix of binary words `x` and `w`, and `xw` and `ww` are overlap-free, then `xw(ws⁻¹)` is overlap-free.
- **Discrepancy**: The lemma omits the length assumption `|x| ≤ |w|` (though the preceding sentence at `Overlap2021.tex:159` mentions "short prefixes `x`", and the proof at `Overlap2021.tex:170–171` deduces that `u` is a prefix of `w` from `|uxu| ≥ |w|` and `xuxu` being a prefix of `xww`, which fails when `|x| > |w|`). Taking `x = 0010` and `w = 01`, both `xw = 001001` and `ww = 0101` are overlap-free and `s = ε`, yet `xw(ws⁻¹) = 00100101` contains the overlap `0010010 = 0(01)0(01)0`.
- **Lean verification and repair**:
  - `Papers.arxiv_2108_04572.lemma_squares_counterexample_gt` exhibits `x = [false, false, true, false]` and `w = [false, true]` with `w.length < x.length`, `IsOverlapFree (x ++ w)`, `IsOverlapFree (w ++ w)`, `longestCommonSuffix x w = []`, and `¬ IsOverlapFree (x ++ w ++ stripSuffix w (longestCommonSuffix x w))`.
  - `Papers.arxiv_2108_04572.isOverlapFree_append_stripSuffix` and `Papers.arxiv_2108_04572.isOverlapFree_append_self_of_lcs_nil` prove the lemma and its `s = ε` corollary under `x.length ≤ w.length`. Both uses in `MainFamily.lean` (`|1001| = 4 ≤ |μ(α_n)|` for `n ≥ 1`, and `|0| = 1 ≤ |α_n|`) satisfy `x.length ≤ w.length`.

### 3. Even-length equality in the ceiling upper bound (`Overlap2021.tex:371–373`)

- **Compiled statement**: Immediately after Theorem ``, the remark claims that the bound `⌈|w|/2⌉ + 1` can be obtained only by overlap-free words of odd length.
- **Discrepancy**: Theorem `` establishes `2 M(w) ≤ |w| + 3` for all overlap-free binary words, and for even `|w| = 2k` this actually yields `2 M(w) ≤ |w| + 2`, i.e., `M(w) ≤ k + 1 = ⌈|w|/2⌉ + 1`. Because `⌈2k / 2⌉ + 1 = (2k + 2) / 2`, attaining `M(w) = ⌈|w|/2⌉ + 1` does *not* force `|w|` to be odd: the overlap-free binary word `w = 00110011` of even length `8` has square centres `{1, 3, 4, 5, 7}` (`M(w) = 5 = ⌈8/2⌉ + 1`). What *does* force `|w|` to be odd is equality in the linear bound `2 M(w) = |w| + 3`.
- **Lean verification and repair**:
  - `Papers.arxiv_2108_04572.exists_even_overlapFree_squareCentreCount_eq_ceil_add_one` exhibits `w = [false, false, true, true, false, false, true, true]` (`IsOverlapFree w`, `Even w.length`, `w.squareCentreCount = (w.length + 1) / 2 + 1`).
  - `Papers.arxiv_2108_04572.two_mul_squareCentreCount_le_add_two_of_even` proves `2 * w.squareCentreCount ≤ w.length + 2` for even-length overlap-free `w`.
  - `Papers.arxiv_2108_04572.odd_length_of_two_mul_squareCentreCount_eq_add_three` proves `Odd w.length` whenever `2 * w.squareCentreCount = w.length + 3` for overlap-free `w`.
