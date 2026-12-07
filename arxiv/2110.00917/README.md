# Binary Code Optimization (`arXiv:2110.00917`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Binary code optimization* (`بهینه‌سازی کدهای دودویی`) by
Parviz Gharehbagheri, Sayeed Hamid Haji Sayeed Javadi, Parvaneh Asghari, and Naser Gharehbagheri.

The source paper (`paper.md`) is written in Persian (*Journal of
Computing Sciences and Information Technology*, Scientific Journal of the Computer Society of Iran,
Vol. 19, No. 1, 2021, pp. 89–98) with an English title and bibliographic record on arXiv. Every
original Persian definition, lemma, theorem, algorithm, worked table, and symmetrization claim is
formalized in English inside `namespace Papers.arxiv_2110_00917` and proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
additional axioms. Section 5 of the paper reports empirical BASIC software timings and compression
percentages on sample multimedia files and contains no formal theorem claims.

## Source & Attribution

- **Title**: *Binary code optimization*
- **Author(s)**: Parviz Gharehbagheri, Sayeed Hamid Haji Sayeed Javadi, Parvaneh Asghari, Naser Gharehbagheri
- **Copyright**: Copyright © 2021 Parviz Gharehbagheri, Sayeed Hamid Haji Sayeed Javadi, Parvaneh Asghari, Naser Gharehbagheri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.00917v1 (`arXiv:2110.00917v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **Mathlib**: `Language` and Kleene star (`Mathlib.Computability.Language`), `List.Palindrome`
  (`Mathlib.Data.List.Palindrome`), `InformationTheory.IsPrefixFree`
  (`Mathlib.InformationTheory.Coding.PrefixFree`), and `InformationTheory.IsUniquelyDecodable`
  (`Mathlib.InformationTheory.Coding.UniquelyDecodable`).
- **CslibFrontier**: `Cslib.Algorithms.Lean.Huffman.CodeTree`, `huffman`, `IsHuffmanBuild`,
  `huffman_spec`, `huffman_optimal`, `huffman_optimal_isPrefixFree`, `CodeTree.encode`,
  `CodeTree.decode`, `CodeTree.decode_encode`, and `CodeTree.length_encode_eq_weightedPathLength_count`
  (`CslibFrontier.Algorithms.Lean.Huffman.TwoQueue`).

## Module Structure

- `Papers/arxiv-2110.00917.lean` — Root umbrella re-exporting all submodules.
- `Papers/arxiv-2110.00917/Defs.lean` — Definitions 1–2, Shannon-like codeword languages `0* 1` and
  `1* 0`, prefix-freeness and unique decodability, greedy parser, and Lemma 1.
- `Papers/arxiv-2110.00917/Compression.lean` — Proposed Huffman-based encoder and decoder, Theorems
  1 and 2 (for both modes and arbitrary valid Huffman tie-breaking), lossless reversibility, and
  the 1-symbol uniquely-decodable boundary analysis.
- `Papers/arxiv-2110.00917/Symmetrization.lean` — Section 6 palindromic codewords
  `{0, 11, 101, 1001, ...}`, fix-freeness, constructive forward and backward decoding round-trips,
  length-preserving bijection, frequency-ordered volume bound (Table 6), and boundary witness.
- `Papers/arxiv-2110.00917/Examples.lean` — Concrete non-degenerate witnesses, Section 2–3 Huffman
  table verifications (Figure 1 and Tables 2, 3, 5), and the Equation (1) complexity witness.

## Source-to-Lean Correspondence

| Source item (`paper.md`) | Original Persian label | Lean declaration(s) in `Papers.arxiv_2110_00917` |
| :--- | :--- | :--- |
| Definition 1 (`paper.md:115`) | `تعریف 1` (1-appended data) | `appendOne`, `IsOneAppended`, `isOneAppended_iff` |
| Definition 2 (`paper.md:115`) | `تعریف 2` (0-appended data) | `appendZero`, `IsZeroAppended`, `isZeroAppended_iff` |
| Shannon-like codewords (`paper.md:111,115`) | `کدکلمه‌های شانونی` (`حالت اول`/`دوم`) | `zeroStarOneWord`, `zeroStarOneLang`, `oneStarZeroWord`, `oneStarZeroLang`, `isPrefixFree_shannonLang`, `isUniquelyDecodable_shannonLang` |
| Lemma 1 (`paper.md:115`) | `لم 1` | `parseZeroStarOne`, `parseOneStarZero`, `lemma1_oneAppended_mem_plus`, `lemma1_oneAppended_unique`, `lemma1_oneAppended_iff`, `lemma1_zeroAppended_mem_plus`, `lemma1_zeroAppended_unique`, `lemma1_zeroAppended_iff` |
| Proposed algorithm (`paper.md:115,160`) | `الگوریتم پیشنهادی` | `proposedTreeOne`, `proposedTreeZero`, `proposedEncodeOne`, `proposedEncodeZero`, `proposedDecode`, `proposedEncode_reversible` |
| Theorem 1 (`paper.md:160-161,117-118`) | `قضیه 1` | `theorem1_positive_compression`, `theorem1_positive_compression_int`, `theorem1_positive_compression_case2`, `theorem1_of_isHuffmanBuild`, `theorem1_of_isHuffmanBuild_sharp` |
| Theorem 2 (`paper.md:120`) | `قضیه 2` | `theorem2_iterated_compression`, `theorem2_iterated_compression_succ`, `theorem2_iterated_antitone`, `theorem2_iterated_le_initial`, `theorem2_iterated_compression_case2`, `theorem2_of_isHuffmanBuild_chain` |
| Section 6 symmetrization (`paper.md:188-211`, Table 6) | `متقارن‌سازی` (`جدول 6`) | `symmetricWord`, `symmetricLang`, `palindrome_symmetricWord`, `reverse_symmetricLang`, `isPrefixFree_symmetricLang`, `isUniquelyDecodable_symmetricLang`, `isPrefixFree_reverse_symmetricLang`, `isUniquelyDecodable_reverse_symmetricLang`, `decodeSymmetric`, `decodeSymmetric_flatten`, `decodeSymmetric_reverse_flatten`, `shannonToSymmetricEquiv`, `length_shannonToSymmetricEquiv`, `symmetrizeDirect`, `length_symmetrizeDirect`, `decode_symmetrizeDirect_forward`, `decode_symmetrizeDirect_backward`, `symmetrizeByFreq`, `symmetrizeByFreq_length_le_appended` |
| Worked tables (`paper.md:25-38,77-154`) | `شکل 1`, `جدول 2–5` | `huffman_section2_example_wpl`, `table2_huffman_wpl`, `table3_huffman_wpl`, `table5_huffman_wpl` |
| Equation (1) (`paper.md:53-58`) | `رابطه (1)` | `equation1_single_codeword_unbounded_length`, `sum_length_parseShannon_appendBit` |

## Formalization Notes

1. **Accounting for the appended delimiter bit in Theorem 1 (`paper.md:117-118, 160-161`, `arXiv:2110.00917`)**:
   In the paper's proof of Theorem 1 (`قضیه 1`), Huffman optimality is compared directly against
   the parsed Shannon-like codewords to conclude `n(f(d)) ≤ n(d)`, leaving implicit the `+ 1` bit
   added when appending the delimiter bit (`appendBit b d` has length `d.length + 1`). The literal
   inequality `n(f(d)) ≤ n(d)` nevertheless holds unconditionally for every `d ∈ {0, 1}*` under
   standard binary Huffman code trees (`Cslib.Algorithms.Lean.Huffman.CodeTree`): every nonempty
   finite subset of `0* 1` (or `1* 0`) is strictly Kraft-subtight, so shortening a longest codeword
   `(!b)^k b ↦ (!b)^k` yields an injective prefix-free code whose weighted bit length is
   `d.length + 1 - freq(wmax) ≤ d.length`. By Huffman optimality over prefix-free codes
   (`huffman_optimal_isPrefixFree`), every valid Huffman tree satisfies
   `bits.length + freq(wmax) ≤ d.length + 1` (`theorem1_of_isHuffmanBuild_sharp`), proving
   `theorem1_positive_compression` (and signed `0 ≤ (d.length : ℤ) - (proposedEncodeOne d).length`
   in `theorem1_positive_compression_int`).

2. **Single-symbol alphabets and unique decodability (`paper.md:115, 160-161`, `arXiv:2110.00917`)**:
   Whenever `appendBit b d` yields at least two distinct codewords, the Huffman tree is a non-leaf
   branch `CodeTree.branch l r`, so every Huffman codeword is nonempty and the encoded stream is
   prefix-free, uniquely decodable, and losslessly decoded back to `d` (`proposedEncode_reversible`).
   When only one distinct codeword occurs, a 1-leaf `CodeTree.leaf` assigns the empty codeword `[]`
   of length `0 ≤ d.length` (the output bitstream alone does not record the repetition count). If
   instead one requires a nonempty (uniquely decodable) codeword on a 1-symbol alphabet, then on
   `d = b^m` (`List.replicate m b`) the appended string `b^(m+1)` decomposes into `m + 1` copies of
   `[b]`, forcing encoded length `≥ m + 1 > d.length`
   (`one_symbol_all_delim_uniquely_decodable_length_gt`). For any nonempty `d`, selecting the
   complementary delimiter `b = !(d.head hne)` avoids this degenerate case and always yields a
   nonempty uniquely-decodable prefix-free code of total length `≤ d.length`
   (`exists_mode_uniquely_decodable_compression_of_ne_nil`).

3. **Appended versus unappended bit length under Section 6 symmetrization (`paper.md:188-211`, Table 6, `arXiv:2110.00917`)**:
   The symmetric codewords `{0, 11, 101, 1001, ...}` are palindromes forming a fix-free
   (prefix-free and suffix-free) code with constructive forward and backward decoding
   (`decodeSymmetric_flatten`, `decodeSymmetric_reverse_flatten`). The length-preserving bijection
   `shannonToSymmetricEquiv` preserves the bit length of the appended data `appendBit b d`
   (`length_symmetrizeDirect`), and frequency-ordered assignment never exceeds
   `(appendBit b d).length` (`symmetrizeByFreq_length_le_appended`). Relative to the unappended
   input length `d.length`, however, the appended delimiter bit can increase length by `1`: on
   `d = [false, true]` (`"01"`, length 2), `appendZero d` yields two distinct `1* 0` codewords
   `[false]` and `[true, false]`, so every injective map into `symmetricLang` has encoded length
   at least `3 > 2` (`symmetrization_exceeds_unappended_length`).

4. **Asymptotic remark in Equation (1) (`paper.md:53-58`, `arXiv:2110.00917`)**:
   Equation (1) simplifies `O(nh) + O(n log n)` to `O(n log n)`, where `n` is the number of
   codewords and `h` is the maximum codeword length. On `d = 0^m`, 1-appending produces a single
   codeword (`n = 1`) of length `h = m + 1` (`equation1_single_codeword_unbounded_length`), so
   `n * h = m + 1` grows without bound at fixed `n = 1` unless an implicit bound such as
   `h = O(log n)` is imposed. In terms of the total input bit length `N = d.length + 1`, the sum
   of codeword lengths satisfies `∑ |w_i| = d.length + 1` (`sum_length_parseShannon_appendBit`), so
   scanning takes `O(N)` time and Huffman tree construction over `k ≤ n ≤ N` distinct codewords
   takes `O(k log k) ≤ O(N log N)` time.
