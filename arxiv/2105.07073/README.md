# N-ary Huffman Encoding Using High-Degree Trees — A Performance Comparison

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, equations, encoding/decoding algorithms,
worked example, and theoretical degree-comparison properties from *N-ary Huffman Encoding Using
High-Degree Trees -- A Performance Comparison* (`arXiv:2105.07073`), verified under standard Lean
axioms.

## Source & Attribution

- **Title**: *N-ary Huffman Encoding Using High-Degree Trees -- A Performance Comparison*
- **Author(s)**: Ioannis S. Xezonakis, Svoronos Leivadaros
- **Copyright**: Copyright © 2021 Ioannis S. Xezonakis, Svoronos Leivadaros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07073 (`arXiv:2105.07073v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, equations, algorithmic specifications,
worked-example calculations, and structural/information-theoretic comparison claims from
`arXiv:2105.07073` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized in full**: Weighted Path Length (Section 1, Equation (1)) and its equality with
  total decoder tree transitions; placeholder leaf count $N_{pl}$ (Section 2.1, Equation (2)) and
  its uniqueness and necessity/sufficiency for forming full $n$-ary trees; edge bit-width
  $b = \lceil \log_2 n \rceil$ (Section 2.1, Equation (3)); the executable $n$-ary Huffman tree
  construction algorithm and its global optimality across full $n$-ary trees, prefix-free codes,
  and uniquely decodable codes; fixed-width binary codebook extraction, 8-bit byte packing with
  zero-fill padding, Fig. 1 file layout, Section 2.2 placeholder-free decoding tree reconstruction,
  and exact lossless end-to-end round-trip; the complete Section 2.3 `"Mississippi River"` 16-mal
  worked example (Tables 1–2, Figs. 2–5); and the theoretical performance comparisons across tree
  degrees $n$ from Sections 3.3.3, 4, and 5 (monotonicity of optimal WPL in $n$, 2-ary optimality
  of encoded bit length and payload compression ratio, two-sided power-of-2 WPL/overhead bounds for
  $4$-ary/$8$-ary/$16$-mal trees, and the Shannon entropy lower bound with bit-packing overhead
  $\lceil \log_2 n \rceil / \log_2 n$).
- **Outside formal proof scope**: Hardware timing, throughput, and CPU branch-misprediction
  measurements (Section 3, Tables 3–7, Figs. 6–11) collected from the authors' C implementation on
  an Intel i3-3110M processor are empirical benchmark observations rather than mathematical
  theorems.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2105_07073` and are re-exported by
[`Papers/arxiv_2105_07073.lean`](Papers/arxiv_2105_07073/):

- [`NaryTree.lean`](Papers/arxiv_2105_07073/NaryTree.lean): `NaryTree`, Weighted Path Length (Eq. (1)), zero-weight
  placeholder leaves, `placeholderCount` (Eq. (2)), and `NaryTree.equivCodeTree` bridging `n = 2`
  to `Cslib.Algorithms.Lean.Huffman.CodeTree`.
- [`Coding.lean`](Papers/arxiv_2105_07073/Coding.lean): `edgeBitWidth` (Eq. (3)), fixed-width binary edge encoding via
  `Cslib.Algorithms.Lean.Huffman.bitsOfNat`/`natOfBits`, Mathlib `InformationTheory.IsPrefixFree`
  and `IsUniquelyDecodable` codebooks, 8-bit byte packing (`packBitsToBytes`/`unpackBytesToBits`),
  `EncodedFile` (Fig. 1), placeholder-free `DecodeTree` reconstruction (Section 2.2), and
  `decodeFileWithSteps_encodeFile` proving lossless round-trip and exact transition count `= WPL`.
- [`NaryKraft.lean`](Papers/arxiv_2105_07073/NaryKraft.lean): constructive finite `n`-ary Kraft converse
  (`exists_isPrefixFree_nary_iff_kraft_le_one`) and exact realization of prefix-free and uniquely
  decodable `n`-ary codes as full `NaryTree n (Option α)` trees via Mathlib's Kraft–McMillan
  inequality.
- [`NaryHuffmanOptimality.lean`](Papers/arxiv_2105_07073/NaryHuffmanOptimality.lean): generalized `n`-ary greedy-choice
  exchange, cherry contraction, full-tree Huffman optimality (`IsNaryHuffmanBuild.weightedPathLength_le`),
  and placeholder-pruning reduction (`exists_minimal_placeholders_wpl_le`).
- [`NaryHuffman.lean`](Papers/arxiv_2105_07073/NaryHuffman.lean): executable Section 2.1 `naryHuffman` algorithm,
  correctness (`naryHuffman_spec`), global optimality (`naryHuffman_optimal_full`,
  `naryHuffman_optimal_isPrefixFree`, `naryHuffman_optimal_isUniquelyDecodable`), and exact WPL
  agreement with `Cslib.Algorithms.Lean.Huffman.huffman` at `n = 2`.
- [`Comparison.lean`](Papers/arxiv_2105_07073/Comparison.lean): `naryHuffman_wpl_antitone_degree`,
  `binary_huffman_wpl_le_edgeBitWidth_mul_nary`, `binary_huffman_encodedBits_le`,
  `binary_huffman_payloadBytes_le`, `payloadCompressionRatio_le_binary`,
  `pow_two_huffman_wpl_bounds` (with `4`-ary, `8`-ary, and `16`-mal specializations),
  `bitPackingOverhead_eq_one_iff`, `bitPackingOverhead_paper_degrees_max_five`, and
  `shannon_lower_bound_nary_binaryBits` (via `Cslib.Probability.PMF.entropy`).
- [`MississippiExample.lean`](Papers/arxiv_2105_07073/MississippiExample.lean): Section 2.3 `"Mississippi River"` 16-mal
  example (`mississippi_table1_frequencies`, `mississippi_placeholder_and_bitwidth`,
  `mississippi_tree16_structure`, `mississippi_tree16_isHuffmanBuild`,
  `mississippi_table2_codewords`, `mississippi_tree16_encode_decode_spec`) and concrete
  multi-degree comparison witness (`mississippi_multidegree_tradeoff_witness`).

## Main Results Mapping

| Paper Section / Equation | Lean Declaration(s) | Summary |
| :--- | :--- | :--- |
| Section 1, Eq. (1) (`WPL`) | `NaryTree.weightedPathLength_eq_sum_leafDepths`, `NaryTree.weightedPathLength_optWeight_eq_sum_symbolDepths` | $\mathrm{WPL}(\mathcal{T}) = \sum w_i d_i$; zero-weight placeholders contribute `0`. |
| Section 1 (decoder transitions) | `decodeFileWithSteps_encodeFile` | Total node transitions during decoding equals $\mathrm{WPL}(\mathcal{T})$. |
| Section 2.1, Eq. (2) (`N_pl`) | `NaryTree.placeholderCount`, `NaryTree.placeholderCount_unique`, `NaryTree.dvd_add_placeholderCount_sub_one`, `NaryTree.exists_naryTree_length_leaves_iff` | Uniqueness and necessity/sufficiency of $N_{pl} = (n - 2) - ((S_{dst} + (n - 3)) \bmod (n - 1))$. |
| Section 2.1 (`n`-ary Huffman) | `naryHuffman`, `naryHuffman_spec`, `naryHuffman_optimal_isPrefixFree`, `naryHuffman_optimal_isUniquelyDecodable`, `naryHuffman_two_wpl_eq_cslib` | Executable $n$-ary Huffman construction, global optimality, and agreement with binary `CslibFrontier` Huffman at $n = 2$. |
| Section 2.1, Eq. (3) (`b`) | `edgeBitWidth_eq_natCeil_logb`, `edgeBitWidth_paper_degrees`, `NaryTree.isPrefixFree_symbolBinaryCodewordSet`, `NaryTree.length_encodeBits_eq_edgeBitWidth_mul_wpl` | $b = \lceil \log_2 n \rceil$, prefix-freeness/unique decodability, and encoded bit length $= b \cdot \mathrm{WPL}(\mathcal{T})$. |
| Sections 2.1–2.2, Fig. 1 | `EncodedFile`, `unpackBytesToBits_packBitsToBytes`, `DecodeTree.ofPathTable_spec`, `decodeFile_encodeFile` | Lossless byte packing/padding, placeholder-free decoding tree reconstruction, and exact message recovery. |
| Section 2.3 (Tables 1–2, Figs. 2–5) | `mississippi_table1_frequencies`, `mississippi_tree16_encode_decode_spec`, `mississippi_multidegree_tradeoff_witness` | Full 16-mal `"Mississippi River"` worked example (`N_pl = 7`, `b = 4`, `68` bits, `4` padding bits, `9` bytes, ratio `17/9`, `17` transitions) and concrete 2/4/8/16-ary tradeoff witness. |
| Sections 3.3.3, 4 & 5 | `naryHuffman_wpl_antitone_degree`, `payloadCompressionRatio_le_binary`, `pow_two_huffman_wpl_bounds`, `bitPackingOverhead_eq_one_iff`, `bitPackingOverhead_paper_degrees_max_five`, `shannon_lower_bound_nary_binaryBits` | WPL monotonicity in $n$, 2-ary bit/payload compression ratio optimality, power-of-2 near-optimality, and Shannon lower bound with bit-packing overhead $\lceil \log_2 n \rceil / \log_2 n$. |

## Upstream Reuse

This formalization builds directly on:

- **Mathlib**: `InformationTheory.IsPrefixFree`, `InformationTheory.IsUniquelyDecodable`,
  `InformationTheory.IsPrefixFree.finsetSum_one_div_card_pow_length_le_one`,
  `InformationTheory.IsUniquelyDecodable.finsetSum_one_div_card_pow_length_le_one`, `Nat.clog`,
  `Real.natCeil_logb_natCast`, `Real.logb`, and `Real.negMulLog`.
- **CslibFrontier**: `Cslib.Algorithms.Lean.Huffman.CodeTree`, `CodeTree.weightedPathLength`,
  `CodeTree.encode`, `CodeTree.length_encode_eq_weightedPathLength_count`,
  `Cslib.Algorithms.Lean.Huffman.bitsOfNat`, `natOfBits`, `rearrangement_nsmul_le`,
  `Cslib.Algorithms.Lean.Huffman.huffman`, `huffman_spec`, `huffman_optimal`,
  `huffman_optimal_isPrefixFree`, and `Cslib.Probability.PMF.entropy`.
