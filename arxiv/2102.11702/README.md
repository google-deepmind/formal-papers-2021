# Lower bounds for corner-free sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`module` system, under standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`) of Ben Green's paper *"Lower bounds for corner-free sets"*
(`arXiv:2102.11702v2`).

## Source & Attribution

- **Title**: *Lower bounds for corner-free sets*
- **Author(s)**: Ben Green
- **Copyright**: Copyright © 2021 Ben Green (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.11702 (`arXiv:2102.11702v2`, submitted 2021-02-23); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

A *corner* in $\mathbb{Z}^2$ is a three-element configuration $(x, y), (x + d, y), (x, y + d)$ with
$d \neq 0$. Ben Green proves that for infinitely many $N$, there exists a corner-free subset
$A \subset [N]^2$ of size at least
$$2^{-(c + o(1)) \sqrt{\log_2 N}} N^2, \qquad c = 2 \sqrt{2 \log_2 \frac{4}{3}} \approx 1.822\dots,$$
improving on Linial–Shraibman's $2\sqrt{\log_2 e} \approx 2.402\dots$ and Behrend's $2\sqrt{2} \approx 2.828\dots$
via an elementary base-$q$ digit-expansion and sphere-slicing construction without entropy or
communication complexity.

All statements, intermediate claims, asymptotic calculations, and the concluding remark of
`arXiv:2102.11702v2` are formalized unconditionally under standard Lean axioms.

## Module Mapping

| Source Component (`arXiv:2102.11702v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Corners in $\mathbb{Z}^2$, base-$q$ digits $\pi(x)$, slice box, and $A_r$ | `Papers.arxiv_2102_11702.Defs` | `IsZCorner`, `IsZCornerFree`, `isZCornerFree_iff_isCornerFree`, `digitsVec`, `eval_digitsVec_eq`, `piVec`, `piVec_injOn`, `sliceBox`, `cornerFreeSet` |
| Cocycle identity and parallelogram rigidity | `Papers.arxiv_2102_11702.CornerFree` | `digitsVec_add_eq_of_slice`, `piVec_add_eq_of_mem_cornerFreeSet`, `parallelogram_norm_sq_eq_zero`, `isCornerFree_cornerFreeSet`, `isZCornerFree_cornerFreeSet` |
| Digit-slice cardinality $(\frac{3}{4}q^2 + O(q))^d$ and pigeonhole over $r$ | `Papers.arxiv_2102_11702.Counting` | `digitSlice`, `card_digitSlice_ge`, `fullSliceBox`, `card_fullSliceBox`, `sliceBoxOffDiag`, `card_sliceBoxOffDiag_ge`, `exists_pos_card_cornerFreeSet_ge` |
| Parameter choice $q = \lfloor (2/\sqrt{3})^d \rfloor$, $N = q^d$, main asymptotic theorem, Remark, and witness | `Papers.arxiv_2102_11702.MainTheorem` | `paramQ`, `paramN`, `greenConst`, `greenConst_approx`, `greenConst_lt_linialShraibman_lt_behrend`, `paramQ_asymptotic`, `dim_asymptotic`, `exists_cornerFreeSet_explicit_log_bound`, `exists_cornerFree_seq_o_one`, `infinitely_many_cornerFree_sets`, `infinitely_many_cornerFree_sets_range`, `infinitely_many_zCornerFree_sets`, `cornerFreeSet_witness_four_two_one` |
| Top-level umbrella export | `Papers.arxiv_2102_11702` | Re-exports `Defs`, `CornerFree`, `Counting`, and `MainTheorem` |
