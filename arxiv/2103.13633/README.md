# Formalization of "A family of projective two-weight linear codes" (`arXiv:2103.13633v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a `sorry`-free Lean 4 formalization of:

> Ziling Heng, Dexiang Li, Jiao Du, and Fuling Chen, *"A family of projective two-weight linear codes"*, `arXiv:2103.13633v1` (2021).

All definitions, lemmas, theorems, and corollaries are formalized inside `namespace Papers.arxiv_2103_13633` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See [Formalization Notes](#formalization-notes) below for two precision clarifications regarding `arXiv:2103.13633v1` (the $s = 1$ minimum distance formula in Theorem 7 and the defining-set length $68 \neq 64$ in Table 1, row 5).

## Module Structure

- `Papers/arxiv_2103_13633/Defs.lean`: subfield tower $K = \mathbb{F}_q \subset F_s = \mathbb{F}_{q^s} \subset E = \mathbb{F}_{q^{2s}}$, norm-trace defining set $D = \{x \in E^{\times} \mid \operatorname{Tr}_{F_s/K}(\operatorname{N}_{E/F_s}(x)) + c = 0\}$, trace linear code $\mathcal{C}_D \le K^D$, and canonical generator matrix.
- `Papers/arxiv_2103_13633/CharacterSums.lean`: additive character orthogonality, relative-norm character sums, exponential sums $\Delta(a, b, c)$ (Lemma 4), defining-set cardinality $n = \lvert D\rvert$ (Lemma 5), and triple exponential sums $S_c(b)$ in all three parameter regimes (Lemma 6).
- `Papers/arxiv_2103_13633/CodeWeights.lean`: exact Hamming weights of nonzero codewords (`main.tex:473-520`), injectivity of the trace encoding map, dimension $\dim_K \mathcal{C}_D = 2s$, full-length property (`IsFullLength`), and minimum Hamming distance at $c = 0$.
- `Papers/arxiv_2103_13633/WeightDistribution.lean`: complete weight distributions, univariate weight enumerators, and minimum Hamming distances of $\mathcal{C}_D$ across all three parameter regimes (Theorem 7, `main.tex:465-470`), plus the $s = 1$ even-characteristic counterexample and sharp repair.
- `Papers/arxiv_2103_13633/DualParameters.lean`: dimension, projectivity, and minimum Hamming distance of the Euclidean dual code $\mathcal{C}_D^{\perp}$ in all four parameter regimes via the second and third $q$-ary Pless power moments (Theorem 8, `main.tex:557-559`).
- `Papers/arxiv_2103_13633/Applications.lean`: strongly regular Calderbank–Kantor code graphs and their connectedness for even $q$ and $c \neq 0$ (Section 4, `main.tex:585-598`), Ashikhmin–Barg minimality of $\mathcal{C}_D$ for $s \ge 3$ (Section 5, `main.tex:608`), and concrete finite-field parameter realizations for all eight rows of Table 1 (`main.tex:536-552`).
- `Papers/arxiv_2103_13633/DesignsAndOpt.lean`: Assmus–Mattson combinatorial $1$-designs for even-characteristic projective two-weight trace codes (Section 5), Massey/Ding–Yuan minimal access-structure counts for $s \ge 3$ (Section 5), Griesmer distance-optimality and almost-optimality bounds for Table 1, and joint non-vacuity witnesses.

## Source Correspondence (`main.tex`, `arXiv:2103.13633v1`)

| Paper Item | Lean Declaration(s) |
| :--- | :--- |
| Section 2 (Lemmas 1–3, `main.tex:270-293`) | Reused from `PaperLib.NumberTheory.GaussSum.QuadraticFiniteField` (recalled in `CharacterSums.lean`) |
| Defining set $D$ & trace code $\mathcal{C}_D$ (Eq. (1), `main.tex:232-238, 295-296`) | `definingSet`, `DefiningCoord`, `traceCodeMap`, `traceCode`, `traceCodeGenMatrix` |
| Lemma 4 (`main.tex:299-313`) | `deltaSum`, `deltaSum_eval`, `deltaSum_one_zero` |
| Lemma 5 (`main.tex:317-325`) | `card_definingCoord_eq`, `card_definingCoord_of_zero`, `card_definingCoord_of_ne_zero` |
| Lemma 6 (`main.tex:336-359`) & Eq. (2) (`main.tex:386-389`) | `charTripleSum`, `charTripleSum_eq_sub_sum_sq`, `charTripleSum_of_zero`, `charTripleSum_of_ne_zero_of_charTwo`, `charTripleSum_of_ne_zero_of_odd` |
| Codeword weight equations (Eqs. (3)–(4) & casewise formulas, `main.tex:473-520`) | `hammingNorm_traceCodeMap_of_zero_of_ne_zero`, `hammingNorm_traceCodeMap_of_ne_zero_of_charTwo`, `hammingNorm_traceCodeMap_of_ne_zero_of_odd` |
| Theorem 7 (`main.tex:465-470`) | `weightDistribution_traceCode_of_zero`, `weightEnumerator_traceCode_of_zero`, `hammingMinDist_traceCode_of_zero`, `weightDistribution_traceCode_of_ne_zero_of_charTwo`, `weightEnumerator_traceCode_of_ne_zero_of_charTwo`, `hammingMinDist_traceCode_of_ne_zero_of_charTwo`, `hammingMinDist_traceCode_of_ne_zero_of_charTwo_eq_one`, `hammingMinDist_traceCode_of_ne_zero_of_charTwo_ne_at_one`, `exists_counterexample_hammingMinDist_traceCode_at_one`, `weightDistribution_traceCode_of_ne_zero_of_odd`, `weightEnumerator_traceCode_of_ne_zero_of_odd`, `hammingMinDist_traceCode_of_ne_zero_of_odd` |
| Table 1 (`main.tex:536-552`) | `table1_row1_binary_5_4_2` through `table1_row8_ternary_30_4_18` (`table1_row5_quaternary_68_4_48`, `table1_row5_quaternary_length_ne_64`), and Griesmer/Solomon–Stiffler optimality & almost-optimality bounds `not_hasLinearCodeParams_table1_row1_succ`, `not_hasLinearCodeParams_table1_row2_succ`, `not_hasLinearCodeParams_table1_row4_succ`, `not_hasLinearCodeParams_table1_row5_printed_succ`, `hasLinearCodeParams_table1_row5_50`, `not_hasLinearCodeParams_table1_row6_succ`, `hasLinearCodeParams_table1_row7_succ`, `not_hasLinearCodeParams_table1_row7_succ_succ`, `hasLinearCodeParams_table1_row8_succ`, `not_hasLinearCodeParams_table1_row8_succ_succ` |
| Theorem 8 (`main.tex:557-559`) | `finrank_euclideanDual_traceCode_of_zero`, `finrank_euclideanDual_traceCode_of_ne_zero`, `isProjective_traceCode_of_zero_of_card_eq_two`, `hammingMinDist_euclideanDual_traceCode_of_zero_of_card_eq_two`, `hammingMinDist_euclideanDual_traceCode_of_zero_of_two_lt_card`, `isProjective_traceCode_of_ne_zero_of_charTwo`, `hammingMinDist_euclideanDual_traceCode_of_ne_zero_of_charTwo`, `hammingMinDist_euclideanDual_traceCode_of_ne_zero_of_odd` |
| Section 4 (`main.tex:585-598`) | `isSRGWith_codeGraph_traceCode`, `connected_codeGraph_traceCode` |
| Section 5 (Minimality & Secret Sharing, `main.tex:608`, Yuan–Ding 2006) | `isMinimalCode_traceCode_of_zero`, `isMinimalCode_traceCode_of_ne_zero_of_charTwo`, `isMinimalCode_traceCode_of_ne_zero_of_odd`, `isMinimalCode_traceCode`, `card_minimalDualAccessSets_traceCode`, `card_minimalDualAccessSets_containing_traceCode_of_not_col_multiple`, `mem_every_minimalDualAccessSet_traceCode_of_col_multiple`, `card_minimalDualAccessSets_containing_subset_traceCode` |
| Section 5 ($1$-Designs via Assmus–Mattson, `main.tex:608`, Ding 2018) | `isOneDesign_supportDesign_traceCode_w₂`, `isOneDesign_supportDesign_traceCode_w₁`, `exists_witness_applications` |

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2103.13633v1`):

1. **Minimum distance formula at $s = 1$ in Theorem 7 (`main.tex:467-468`)**: When $c \in \mathbb{F}_q^*$ and $q$ is even, the weight enumerator formula $1 + (q^s + 1)(q^{s-1} - 1)z^{q^{2s-2}(q-1)} + (q^s + 1)(q^s - q^{s-1})z^{q^{2s-2}(q-1) + q^{s-1}}$ holds for every $s \ge 1$ (`weightEnumerator_traceCode_of_ne_zero_of_charTwo`). However, at $s = 1$ (including Table 1 rows 4 and 6: $[5, 2, 4]_4$ and $[9, 2, 8]_8$), the multiplicity $(q^s + 1)(q^{s-1} - 1) = (q + 1)(1 - 1) = 0$ vanishes, so $\mathcal{C}_D$ is a one-weight $[q + 1, 2, q]_q$ MDS code with minimum distance $q$ rather than $q^{2\cdot 1 - 2}(q - 1) = q - 1$. In `Papers/arxiv_2103_13633/WeightDistribution.lean`, `exists_counterexample_hammingMinDist_traceCode_at_one` and `hammingMinDist_traceCode_of_ne_zero_of_charTwo_ne_at_one` formalize the counterexample at $s = 1$ under standard Lean axioms, `hammingMinDist_traceCode_of_ne_zero_of_charTwo_eq_one` proves the exact $s = 1$ minimum distance $q$, and `hammingMinDist_traceCode_of_ne_zero_of_charTwo` establishes $d(\mathcal{C}_D) = q^{2s-2}(q - 1)$ for all $s > 1$. Correspondingly, in `Papers/arxiv_2103_13633/DesignsAndOpt.lean`, the Assmus–Mattson $1$-design for weight $w_1$ (`isOneDesign_supportDesign_traceCode_w₁`) applies for $s > 1$, while the $1$-design for $w_2$ (`isOneDesign_supportDesign_traceCode_w₂`) holds for all $s \ge 1$ (with $w_2 = q$ at $s = 1$).
2. **Code length and optimality in Table 1, Row 5 (`main.tex:545`)**: Row 5 with $c = 1$, $m = 4$ ($s = 2$), and $q = 4$ prints $[64, 4, 48]_4$ (`Optimal`). Under Lemma 5 (`main.tex:317-325`, `card_definingCoord_of_ne_zero`), when $c \in \mathbb{F}_q^*$ the defining-set length is $n = \lvert D\rvert = q^{s-1}(q^s + 1)$, which for $q = 4$ and $s = 2$ evaluates to $4^{2-1}(4^2 + 1) = 4 \cdot 17 = 68 \neq 64$. In `Papers/arxiv_2103_13633/Applications.lean`, `table1_row5_quaternary_length_ne_64` proves $\lvert D\rvert \neq 64$ for every degree-$4$ extension over $\mathbb{F}_4$ at $c = 1$, and `table1_row5_quaternary_68_4_48` constructs the explicit realization with parameters $[68, 4, 48]_4$. In `Papers/arxiv_2103_13633/DesignsAndOpt.lean`, `not_hasLinearCodeParams_table1_row5_printed_succ` proves no $[64, 4, 49]_4$ linear code exists (matching the printed `"Optimal"` entry for length $64$), whereas `hasLinearCodeParams_table1_row5_50` constructs a $[68, 4, 50]_4$ code showing the realized $[68, 4, 48]_4$ code is not distance-optimal.

## Source & Attribution

- **Title**: *A family of projective two-weight linear codes*
- **Author(s)**: Ziling Heng, Dexiang Li, Jiao Du, Fuling Chen
- **Copyright**: Copyright © 2021 Ziling Heng, Dexiang Li, Jiao Du, Fuling Chen (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2103.13633> (`arXiv:2103.13633v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
