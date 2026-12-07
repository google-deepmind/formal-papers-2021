# Formalization of `arXiv:2109.11013v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Sai Teja Somu and Vidyanshu Mishra, *On a Generalization of Tupper's Formula for $m$ Colours and $n$ Dimensions* (`arXiv:2109.11013v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No mathematical statement discrepancies were found between `Tuppersformulageneralizationformcoloursandndimensions_arxiv.tex` (`arXiv:2109.11013v1`) and the Lean 4 formalization.

### Editorial Notes on Source Numbering

- In `Tuppersformulageneralizationformcoloursandndimensions_arxiv.tex` (`arXiv:2109.11013v1`, lines 18–20), the environments `\newtheorem{Lemma 1}[Main]{Lemma}` and `\newtheorem{Lemma 2}[Main]{Lemma}` share the `Main` theorem counter, so LaTeX renders Theorem 1 (`\begin{Main}`, line 67) as Theorem 1, `\begin{Lemma 1}` (line 80) as Lemma 2, and `\begin{Lemma 2}` (line 88) as Lemma 3. Consequently, the prose citations on lines 97 ("from Lemma 2") and 102 ("from Lemma 3") match the rendered LaTeX numbering while referring to `\begin{Lemma 1}` and `\begin{Lemma 2}`, respectively.

## Source & Attribution

- **Title**: *On a Generalization of Tupper's Formula for $m$ Colours and $n$ Dimensions*
- **Author(s)**: Sai Teja Somu, Vidyanshu Mishra
- **Copyright**: Copyright © 2021 Sai Teja Somu, Vidyanshu Mishra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.11013 (`arXiv:2109.11013v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Formalized Results

All definitions, intermediate lemmas, specializations, and the main theorem of `arXiv:2109.11013v1` are formalized under standard Lean axioms:

- **`Papers/arxiv_2109_11013/Defs.lean`**: Defines the real modulo operation `realMod x m = x - m * ⌊x / m⌋`, the base parameter `baseParam m A = A₁ + ⋯ + Aₙ + m`, the integer hypervoxel grid `voxelBox A = [0, A₁) × ⋯ × [0, Aₙ) ∩ ℤⁿ`, the shifted real hyperrectangle `shiftedRealBox A k`, the shifted floor tuple `shiftedFloorTuple k x`, the base-`R` exponent `voxelExponent`, the encoding constant `encodeConstant`, and the family of `m` generalized Tupper functions `tupperFormula`.
- **`Papers/arxiv_2109_11013/Lemmas.lean`**: Proves Lemma 2 (`floor_last_div_baseParam` and `floor_last_emod_baseParam` for `xₙ - k ∈ [0, Aₙ)`), Lemma 3 (`half_lt_floor_realMod_two_pow_sum_iff`, characterizing `1 / 2 < ⌊bmod(∑_{a ∈ I} 2^a, 2)⌋` via `0 ∈ I`), and signed base-`R` digit uniqueness (`signedBaseREval_eq_zero_iff` and `voxelExponent_injOn`).
- **`Papers/arxiv_2109_11013/MainTheorem.lean`**: Proves Theorem 1 (`tupper_generalization`) for arbitrary `n ≥ 2`, `m ≥ 1`, and positive dimensions `A₁, ..., Aₙ`, the multi-colour hypervoxel partition corollary (`tupper_colour_partition`), the 3-colour `50 × 15` (`R = 68`) specialization (`threeColourFormula_eq` and `tupper_three_colour_2d`, corresponding to Equations (2)–(4)), the `106 × 17` 2D specialization (`tupper_monochrome_2d`), and a concrete non-degenerate 3-colour witness (`nonvacuous_three_colour_witness`).
