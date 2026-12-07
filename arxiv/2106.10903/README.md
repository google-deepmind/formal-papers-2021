# Infinite Families of Linear Codes Supporting More $t$-Designs (`arXiv:2106.10903`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Qianqian Yan and Junling Zhou,
*"Infinite Families of Linear Codes Supporting More $t$-Designs"* (`arXiv:2106.10903`). All
definitions, lemmas, propositions, theorems, corollaries, remarks, and worked numerical examples in
the paper are formalized inside `namespace Papers.arxiv_2106_10903` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

## Formalization Notes

Three minor discrepancies in `arXiv:2106.10903` were found, formally disproved on concrete finite
fields under standard Lean axioms, and amended:

1. **Lemma 2.8 (`main.tex`, lines 286–290)**: at $m = 4$ ($q = 16$), $\lambda = 0$ and the block
   family is empty; the $3$-design claim holds for all even $m \ge 6$.
2. **Theorem 3.5 (`main.tex`, lines 368–380)**: for even $m \ge 4$, the true $3$-design index of
   $\mathcal{B}^{\overline{b}}_{\sigma_{5,3}, q+1}$ is $(q - 4)(q - 6)/2$ rather than
   $(q^2 - 10q + 26)/2$ (smaller by $1$, as $60 \ne 61$ at $m = 4$).
3. **Lemma 5.1(2) (`main.tex`, lines 773–774, 790–791)**: the converse direction requires the
   double-root condition $\sigma_{5,3}(B - u_i) = 0$ on the chosen $u_i \in B$.

Full details and Lean declaration references are given in `## Formalization Notes`.

Source: Qianqian Yan and Junling Zhou, *"Infinite Families of Linear Codes Supporting More
$t$-Designs"*, `arXiv:2106.10903` (`main.tex`), DOI:
`10.1109/tit.2022.3156072`.

Each discrepancy below was identified during formalization, formally verified via an explicit
counterexample under standard Lean axioms, and paired with a sharp amended theorem supporting all
downstream results.

### 1. Lemma 2.8 (``, `main.tex`, lines 286–290)

- **Source statement**: For $q = 2^m$ with even $m \ge 4$, the incidence structure
  $(U_{q+1}, \mathcal{B}_{\sigma_{6,3}, q+1} \setminus \mathcal{B}^0_{\sigma_{6,3}, q+1})$ forms
  a $3$-$(q + 1, 6, \frac{(q - 4)(q - 16)}{6})$ design.
- **Note**: At $m = 4$ ($q = 16$), the stated index is $\lambda = \frac{12 \cdot 0}{6} = 0$
  and the block set $\mathcal{B}_{\sigma_{6,3}, 17} \setminus \mathcal{B}^0_{\sigma_{6,3}, 17}$ is
  empty, violating the positivity condition $\lambda > 0$ required of a $t$-design (Section 1,
  `main.tex`, lines 93–94; cf. line 852). The same boundary condition applies to the weight-$6$ design of
  $\mathcal{C}_{(q, q+1, 4, 1)}$ for even $m$ in Section 4 (which is supported by this block set).
- **Formalized counterexamples**:
  - `Papers.arxiv_2106_10903.espBlocks_six_three_sdiff_espZeroSixBlocks_eq_empty_of_four`
  - `Papers.arxiv_2106_10903.not_isTDesign_espBlocks_six_three_sdiff_espZeroSixBlocks_of_four`
  - `Papers.arxiv_2106_10903.exists_counterexample_lemma28_m_eq_four` (concrete finite-field
    witness inside `GaloisField 2 8`)
- **Formalization**: Require even $m \ge 6$ (`Papers.arxiv_2106_10903.isTDesign_espBlocks_six_three_sdiff_espZeroSixBlocks`
  and `Papers.arxiv_2106_10903.supportsTDesign_bchCode_four_six_of_even`). The block-count
  formula (`card_espBlocks_six_three_sdiff_espZeroSixBlocks`) and subset-incidence count
  (`card_filter_subset_espBlocks_six_three_sdiff_espZeroSixBlocks`) remain valid for all even
  $m \ge 4$.

### 2. Theorem 3.5 (``, `main.tex`, lines 368–380; Table 4, line 1011)

- **Source statement**: For $q = 2^m$ with even $m \ge 4$,
  $(U_{q+1}, \mathcal{B}^{\overline{b}}_{\sigma_{5,3}, q+1})$ forms a
  $3$-$(q + 1, 5, \frac{q^2 - 10q + 26}{2})$ design.
- **Note**: In the proof (`main.tex`, line 376), for a fixed $3$-subset
  $E = \{u_1, u_2, u_3\} \subseteq U_{q+1}$, the unique block $B_0 \in \mathcal{B}_{\sigma_{5,2}, q+1}$
  containing $E$ is counted inside $\mathcal{B}_1$, yielding $|\mathcal{B}_1| = 1 + 2(q - 4)$ and
  $|\mathcal{B}_1| + |\mathcal{B}_2| = \frac{q^2 - 10q + 26}{2}$. However, $\sigma_{5,2}(B_0) = 0$
  implies $\sigma_{5,3}(B_0) = 0$ (Lemma 3.2), so $\sigma_{5,3}(B_0 - u) = 0$ for every $u \in B_0$;
  consequently $B_0 \in \mathcal{B}^b_{\sigma_{5,3}, q+1}$ and is excluded from
  $\mathcal{B}^{\overline{b}}_{\sigma_{5,3}, q+1} = \mathcal{B}^u_{\sigma_{5,3}, q+1} \setminus \mathcal{B}^b_{\sigma_{5,3}, q+1}$.
  Thus $|\mathcal{B}_1| = 2(q - 4)$ and the true index is
  $\lambda = \frac{(q - 4)(q - 6)}{2} = \frac{q^2 - 10q + 24}{2}$, which is smaller by $1$ for every
  even $m \ge 4$ (at $m = 4$, $q = 16$, every $3$-subset lies in $60$ blocks rather than $61$).
- **Formalized counterexamples**:
  - `Papers.arxiv_2106_10903.not_isTDesign_espBarBBlocks_five_three_paper_lambda_of_four`
  - `Papers.arxiv_2106_10903.exists_counterexample_theorem35_m_eq_four` (concrete finite-field
    witness inside `GaloisField 2 8`)
- **Formalization**: For all even $m \ge 4$, $(U_{q+1}, \mathcal{B}^{\overline{b}}_{\sigma_{5,3}, q+1})$
  is a $3$-$(q + 1, 5, \frac{(q - 4)(q - 6)}{2})$ design
  (`Papers.arxiv_2106_10903.isTDesign_espBarBBlocks_five_three_of_even`, with block count
  `Papers.arxiv_2106_10903.card_espBarBBlocks_five_three_of_even`).

### 3. Lemma 5.1(2) (``, `main.tex`, lines 773–774, 790–791)

- **Source statement**: For $f(u) = \mathrm{Tr}_{q^2/q}(au + bu^2 + cu^3)$ with
  $(a, b, c) \in \mathbb{F}_{q^2}^3 \setminus \{(0, 0, 0)\}$, $|\mathrm{zero}(f)| = 5$ if and only
  if there exist $B \in \mathcal{B}^b_{\sigma_{5,3}, q+1}$, $u_i \in B$, and $\tau \in \mathbb{F}_q^*$
  such that $a = \frac{\tau(\sigma_{5,2}(B) + u_i \sigma_{5,1}(B))}{\sqrt{u_i \sigma_{5,5}(B)}}$,
  $b = \frac{\tau(\sigma_{5,1}(B) + u_i)}{\sqrt{u_i \sigma_{5,5}(B)}}$, and
  $c = \frac{\tau}{\sqrt{u_i \sigma_{5,5}(B)}}$.
- **Note**: The converse direction quantifies over an arbitrary $u_i \in B$ without requiring
  that $u_i$ be the element witnessing $B \in \mathcal{B}^b_{\sigma_{5,3}, q+1}$, namely
  $\sigma_{5,3}(B - u_i) = \sigma_{5,3}(B) + u_i \sigma_{5,2}(B) = 0$. When $u_i \in B$ satisfies
  $\sigma_{5,3}(B - u_i) \ne 0$, the product $c(u + u_i)\prod_{u_j \in B}(u + u_j)$ has a nonzero
  $u^3$-coefficient, so $f(u)$ does not factor as claimed on `main.tex`, line 791, and need not have
  $5$ zeros in $U_{q+1}$.
- **Formalized counterexample**:
  - `Papers.arxiv_2106_10903.lemma5_1_part2_erratum_counterexample` (concrete witness over
    $\mathbb{F}_{2^5} \subset \mathbb{F}_{2^{10}}$ producing $(a, b, c) \ne (0, 0, 0)$ with
    $|\mathrm{zero}(f)| \ne 5$)
- **Formalization**: Add the side condition $\sigma_{5,3}(B - u_i) = 0$
  (`espShiftEval 3 B (((u_i : Eˣ) : E)) = 0`) on the witness element $u_i \in B$
  (`Papers.arxiv_2106_10903.card_zeroSet_traceWord123_eq_five_iff`), which preserves all
  downstream applications in Section 5 (Theorem 5.2, Example 5.3, and Theorem 5.13).

## Source & Attribution

- **Title**: *Infinite Families of Linear Codes Supporting More t-Designs*
- **Author(s)**: Qianqian Yan, Junling Zhou
- **Copyright**: Copyright © 2022 Qianqian Yan, Junling Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.10903 (`arXiv:2106.10903v2`); DOI: https://doi.org/10.1109/tit.2022.3156072; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Architecture

Let $q = 2^m$ ($m \ge 4$) and let $U_{q+1} \subset \mathbb{F}_{q^2}^\times$ be the multiplicative
subgroup of $(q + 1)$-st roots of unity (`rootsOfUnity (Fintype.card F + 1) E`). Using
elementary symmetric polynomials $\sigma_{k, l}$ and their shifted variants
($\mathcal{B}^u_{\sigma_{k,l}, q+1}$, $\mathcal{B}^b_{\sigma_{k,l}, q+1}$,
$\mathcal{B}^{\overline{b}}_{\sigma_{k,l}, q+1}$, $\mathcal{B}^0_{\sigma_{k,l}, q+1}$), the
formalization establishes:

1. **Designs from elementary symmetric polynomials and their variants (Sections 2–3)**:
   the Steiner system $S(3, 5, q + 1)$ from $\mathcal{B}_{\sigma_{5,2}, q+1}$, $3$- and $4$-designs
   from $\mathcal{B}_{\sigma_{6,3}, q+1}$ and $\mathcal{B}^0_{\sigma_{6,3}, q+1}$, and new infinite
   families of $3$- and $4$-designs from variants of $\sigma_{4,2}$, $\sigma_{5,3}$, $\sigma_{6,2}$,
   and $\sigma_{7,3}$.
2. **BCH codes supporting $t$-designs (Section 4)**:
   the narrow-sense BCH code $\mathcal{C}_{(q, q+1, 4, 1)}$ is Near MDS for odd $m \ge 5$ and
   $\mathrm{A}^2\mathrm{MDS}$ for even $m \ge 4$. Its weight-$5$, weight-$6$, and weight-$7$
   codewords support infinite families of $3$- and $4$-designs (with weight-$7$ supports isomorphic
   to the complementary designs of $\mathcal{B}^u_{\sigma_{7,3}, q+1}$), together with the concrete
   weight distributions and design parameters at $q = 64$ and $q = 32$.
3. **Trace codes, $\mathrm{PGL}(2, q)$ invariance, and Alltop's family (Section 5)**:
   the dual code $\mathcal{C}_{(q, q+1, 4, 1)}^\perp \cong \mathrm{Tr}_{q^2/q}(\mathcal{C}_{\{1,2,3\}})$
   is invariant under $\mathrm{Stab}_{U_{q+1}} \cong \mathrm{PGL}(2, q)$, supporting $3$-designs for
   every nonzero weight; for odd $m \ge 5$, its weight-$(q - 4)$ codewords support a
   $4$-$(q + 1, q - 4, \binom{q - 4}{4})$ design whose supplementary $4$-$(q + 1, 5, 5)$ design
   $(U_{q+1}, \mathcal{B}^b_{\sigma_{5,3}, q+1})$ is isomorphic to Alltop's $1969$ family of short
   $\mathrm{PGL}(2, q)$-orbits.

## Module Map

- `Papers/arxiv_2106_10903.lean`: top-level umbrella re-exporting all 12 paper modules.
- `Papers/arxiv_2106_10903/Defs.lean`: unit-circle coordinates $U_{q+1}$, ESP and shifted-ESP
  evaluations, block families ($\mathcal{B}$, $\mathcal{B}^u$, $\mathcal{B}^b$,
  $\mathcal{B}^{\overline{b}}$, $\mathcal{B}^0$), reciprocal duality, and Lemma 3.2.
- `Papers/arxiv_2106_10903/EspSteiner.lean`: Section 2 Lemmas 2.1–2.3 and the Steiner system
  $S(3, 5, q + 1)$.
- `Papers/arxiv_2106_10903/EspPreliminaries.lean`: Section 2 Lemmas 2.4–2.8 (including Note 1),
  Corollaries 2.6–2.7, and Theorems 2.9–2.10.
- `Papers/arxiv_2106_10903/EspVariantFiveSix.lean`: Section 3 Theorems 3.1, 3.3, Remark 3.4,
  Theorem 3.5 (including Note 2), and Theorem 3.6.
- `Papers/arxiv_2106_10903/EspVariantSeven.lean`: Section 3 Lemma 3.7, Theorems 3.8, 3.9, and 3.11.
- `Papers/arxiv_2106_10903/PglStabilizer.lean`: Section 5.2 setwise stabilizer
  $\mathrm{Stab}_{U_{q+1}} \le \mathrm{PGL}(2, q^2)$, Lemma 5.6, and Proposition 5.7.
- `Papers/arxiv_2106_10903/PglAlltop.lean`: Section 5.3 Table 3 involutions, Lemma 5.10, and
  Lemma 5.11.
- `Papers/arxiv_2106_10903/PglAlltopCount.lean`: Alltop short-orbit block family, stabilizer order
  $4$, and cardinality $\binom{q + 1}{4}$.
- `Papers/arxiv_2106_10903/TraceCodeCore.lean`: Section 5.1–5.2 trace/BCH Euclidean duality,
  dimensions, Lemma 5.1 (including Note 3), and Theorem 5.8.
- `Papers/arxiv_2106_10903/BchCodeWeights.lean`: Section 4 Lemma 4.1 and Lemma 4.2(i)–(ii).
- `Papers/arxiv_2106_10903/BchDesigns.lean`: Section 4 Lemma 4.2(iii), Lemmas 4.3–4.8, Theorems 4.7
  and 4.9, Examples 4.10–4.11, and the Near MDS weight completion of Example 5.3.
- `Papers/arxiv_2106_10903/TraceAlltopDesigns.lean`: Section 5 Theorem 5.2, Example 5.3, Lemma 5.4,
  Corollary 5.5, Corollary 5.9, Lemma 5.12, and Theorem 5.13.

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Combinatorics/Design/Supplementary.lean`: Steiner designs, supplementary designs
  (point complementation), and complementary $k$-uniform designs.
- `PaperLib/InformationTheory/Coding/CyclicBCHCode.lean`: general cyclic and narrow-sense BCH
  codes of arbitrary length and offset with the BCH minimum-distance bound.
- `PaperLib/InformationTheory/Coding/SingletonDefect.lean`: Singleton defect, $\mathrm{A}^s\mathrm{MDS}$
  and Near MDS codes, Faldum–Willems weight identities, and Dodunekov–Landgev formulas.
- `PaperLib/InformationTheory/Coding/SubfieldTrace.lean`: subfield subcodes, trace codes,
  Delsarte's theorem, and Galois-closure characterizations.
- `PaperLib/InformationTheory/Coding/SupportDesignExt.lean`: codeword-support block designs,
  permutation-equivalence transport, and scalar-uniqueness weight counts.

## Result Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2106_10903.*`) |
|---|---|
| Lemma 2.1 (``) | `card_espExcludedS1`, `disjoint_espExcludedS1`, `card_espExcludedS`, `notMem_espExcludedS_of_espEval_two_eq_zero` |
| Lemma 2.2 (``) | `espEval_two_ne_zero_of_odd`, `espBlocks_five_two_eq_empty_of_odd` |
| Lemma 2.3 (``) | `isSteinerSystem_espBlocks_five_two` |
| Lemma 2.4 (``) | `isTDesign_espBlocks_six_three_of_odd` |
| Lemma 2.5 (``) | `isTDesign_espBlocks_six_three_of_even` |
| Corollary 2.6 (``) | `card_espSixThreeT1`, `card_espSixThreeT2` |
| Corollary 2.7 (``) | `card_inter_le_two_of_mem_espBlocks_five_two`, `card_inter_le_five_of_mem_espBlocks_six_three`, `espEval_two_inter_eq_zero_of_card_inter_eq_five`, `card_inter_le_four_of_mem_espBlocks_six_three_of_odd` |
| Lemma 2.8 (``) | `isTDesign_espZeroSixBlocks`, `isTDesign_espBlocks_six_three_sdiff_espZeroSixBlocks` (repaired for $m \ge 6$; see `## Formalization Notes`) |
| Theorem 2.9 (``) | `espUBlocks_five_two_eq_espBlocks`, `isSteinerSystem_espUBlocks_five_two` |
| Theorem 2.10 (``) | `espUBlocks_six_three_eq_espBlocks`, `isTDesign_espUBlocks_six_three_of_even`, `isTDesign_espUBlocks_six_three_of_odd` |
| Theorem 3.1 (``) | `isTDesign_espUBlocks_four_two` |
| Lemma 3.2 (``) | `espEval_three_insert_eq_zero_of_espEval_two_eq_zero` |
| Theorem 3.3 (``) & Remark 3.4 | `isTDesign_espBBlocks_five_three_of_odd`, `isTDesign_espUBlocks_five_three_of_odd`, `isTDesign_espBarBBlocks_five_three_of_odd`, `sum_espBBlocks_five_three_weight` |
| Theorem 3.5 (``) | `isTDesign_espBarBBlocks_five_three_of_even` (repaired index $(q - 4)(q - 6)/2$; see `## Formalization Notes`) |
| Theorem 3.6 (``) | `espBBlocks_six_two_eq_espZeroSixBlocks`, `isTDesign_espBBlocks_six_two` |
| Lemma 3.7 (``) | `mem_espUBlocks_seven_three_iff` |
| Theorem 3.8 (``) | `isTDesign_espUBlocks_seven_three_of_odd` |
| Theorem 3.9 (``) | `isTDesign_espUBlocks_seven_three_of_even` |
| Theorem 3.11 (``) | `isTDesign_espZeroSevenBlocks` |
| Lemma 4.1 (``) | `bchCode_four_parameters` |
| Lemma 4.2 (``) & Claim | `weightSupportBlocks_unitCircleBCHCode_four_five_eq_espBlocks`, `weightSupportBlocks_unitCircleBCHCode_four_six_eq_sdiff`, `weightSupportBlocks_unitCircleBCHCode_four_six_of_odd`, `not_exists_unitCircleBCHCode_four_support_erase_of_even`, `weightSupportBlocks_bchCode_four_seven_subset` |
| Lemma 4.3 (``) | `scalar_unique_of_mem_unitCircleBCHCode_four`, `card_weightSupportBlocks_mul_eq_weightDistribution_bchCode_four` |
| Lemmas 4.4–4.5 (``, ``) | `weightDistribution_card_sub_hammingMinDist_euclideanDual_add_of_hasSingletonDefect`, `nearMDS_weightDistribution_formula` |
| Lemma 4.6 (``) & Theorem 4.7 (``) | `weightSupportBlocks_unitCircleBCHCode_four_seven_of_odd`, `supportsTDesign_bchCode_four_seven_of_odd` |
| Lemma 4.8 (``) & Theorem 4.9 (``) | `weightSupportBlocks_unitCircleBCHCode_four_seven_of_even`, `supportsTDesign_bchCode_four_seven_of_even` |
| Examples 4.10 & 4.11 | `example_bchCode_four_m_eq_six`, `example_bchCode_four_m_eq_five` |
| Lemma 5.1 (``) | `card_zeroSet_traceWord123_le_six`, `card_zeroSet_traceWord123_eq_six_iff`, `card_zeroSet_traceWord123_eq_five_iff` (repaired converse; see `## Formalization Notes`) |
| Theorem 5.2 (``) | `supportsTDesign_traceCode123_card_sub_four`, `supportsTDesign_traceCode123_card_sub_five` |
| Example 5.3 | `example5_3_traceCode123`, `example_traceCode123_weights_m_eq_five` |
| Lemma 5.4 (``) & Corollary 5.5 | `espUBlocks_four_two_eq_symmPolyBlocks`, `supportsTDesign_dual_traceCode35_four` |
| Lemma 5.6 (``) & Prop. 5.7 (``) | `stabUnitCircle_eq_closure`, `exists_conj_pglMap_range_eq_stabUnitCircle` |
| Theorem 5.8 (``) & Cor. 5.9 (``) | `supportsTDesign_traceCode_cyclicCode123`, `espBBlocks_five_three_invariant` |
| Lemmas 5.10–5.11 (``, ``) | `pgl_orderOf_and_fixedPoint_of_card_five_fixed`, `pgl_eq_five_tuple_of_card_five_fixed`, `exists_stabUnitCircle_image_eq_of_card_five_fixed` |
| Lemma 5.12 (``) & Theorem 5.13 | `espBBlocks_five_three_eq_alltopUnitCircleBlocks`, `traceCode123_supports_supplementary_alltop`, `isTDesign_alltopBlocks` |
