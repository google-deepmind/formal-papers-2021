# Formalizing Groups in Type Theory (`arXiv:2102.09125v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **Farida Kachapova, *Formalizing Groups in Type Theory*** (`arXiv:2102.09125v1`).

## Formalization Notes

Source: Farida Kachapova, *Formalizing Groups in Type Theory*, `arXiv:2102.09125v1` (submitted 2021-02-17, `Groups.tex`).

## Source & Attribution

- **Title**: *Formalizing Groups in Type Theory*
- **Author**: Farida Kachapova
- **Source**: [https://arxiv.org/abs/2102.09125](https://arxiv.org/abs/2102.09125) (`arXiv:2102.09125`, submitted 2021-02-17, `math.LO`)
- **Copyright**: Copyright © 2021 Farida Kachapova (retained under the Creative Commons license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This formalization (`Papers/arxiv_2102_09125.lean`, `Papers/arxiv_2102_09125/*.lean`, and `README.md`) is an AI-generated adapted work translating and formalizing the mathematical definitions, examples, propositions, theorems, and proofs of `Groups.tex` into Lean 4.
- **Non-Endorsement**: Nothing in this formalization or documentation implies endorsement by Farida Kachapova or Auckland University of Technology.

## Scope

- **Coverage**: Formalizes all mathematical definitions, examples, lemmas, propositions, theorems, and corollaries of **Sections 2–5** (and the full **Appendix**) of `Groups.tex`. Subsections 2.1–2.3 and 2.5 introduce the Calculus of Constructions with Definitions ($\lambda D$), intensional equality, sets as predicates, and the $\iota$-descriptor, which correspond directly to Lean's native `Prop`, `Eq`, `Set`, `ExistsUnique`, and classical choice. Section 6 (*Conclusion*) is informal narrative commentary.
- **Canonical Bridges & Generalizations**:
  - Alongside the paper's subset-based group formulations (`IsTypeGroup`, `IsDepGroup`, `IsSubsetGroup`, `IsSubgroupOn`, `IsNormalSubgroupOn`, `quotientGroupSet`), each module provides direct bridges to Mathlib's canonical `Semigroup`, `Monoid`, `Group`, `CommGroup`, `Units`, `Function.End`, `Equiv.Perm`, `Subgroup`, `Subgroup.Normal`, `QuotientGroup`, `ZMod`, `Setoid`, `Partition`, and `OrderIso`.
  - Redundant hypotheses from the flag-style proofs that are unused in Lean (such as `0 < m` in `example:mZ` and `z ∈ G` in `theorem:axiom_corollary` parts 1–2, or unneeded ambient group hypotheses in `lemma:subgroup` part 2, `lemma:triv-subgroups` parts 3–4, `prop:normal-criteria` parts 2→3 and 5→1, and `theorem:product-subnormal` part 1) are omitted to give strictly stronger statements while preserving all original paper consequences.
  - Non-vacuity witnesses instantiate the theory on non-abelian finite symmetric groups (`permSet (Fin 3)` and `Equiv.Perm (Fin 3)`) as well as integer residue groups (`ℤ / mℤ`).

## Modules

| Module | Coverage |
|:--- |:--- |
| [`Papers/arxiv_2102_09125.lean`](Papers/arxiv_2102_09125/) | Umbrella module re-exporting all submodules |
| [`Section2.lean`](Papers/arxiv_2102_09125/Section2.lean) | Section 2 (subsections 2.4–2.6): subset binary relations, partitions vs. equivalence relations, total function extensions (`extendFn1`, `extendFn2`), and `Setoid`/`Partition` bridges |
| [`GroupDefs.lean`](Papers/arxiv_2102_09125/GroupDefs.lean) | Section 3: type-level, dependent-subset, and total-operation group definitions, equivalence of definitions, invertible elements of a monoid, permutation group (`permSet`), and basic cancellation/inversion laws |
| [`Subgroups.lean`](Papers/arxiv_2102_09125/Subgroups.lean) | Section 4: subgroups (`IsSubgroupOn`), coset relation (`cosetRel`), `mℤ` subgroups, set products and cosets, associativity and inversion laws, conjugate subgroups, and permutable subgroups |
| [`NormalQuotient.lean`](Papers/arxiv_2102_09125/NormalQuotient.lean) | Section 5: conjugation equivalence relations, normal subgroups (`IsNormalSubgroupOn`), five-way normality criteria, product of normal subgroups, quotient groups (`quotientGroupSet`, `zmodSet`), and the Correspondence Theorem |

## Paper-to-Lean Correspondence

| Paper Item (`Groups.tex`) | Lean Declaration(s) (`Papers.arxiv_2102_09125`) |
|:--- |:--- |
| Def. 2.1 (``) | `Consistent0`, `consistent0_def`, `consistent0_all` |
| Lem. 2.2 (``) | `relationExt`, `relationExt_iff`, `relationExt_iff_of_consistent0` |
| Def. 2.3 (``) | `ReflOn`, `SymmOn`, `TransOn`, `EquivRelOn`, `IsPartitionOn` |
| Prop. 2.4 (``) | `equivRelOn_iff_isPartitionOn`, `equivRelOn_iff_equivalence`, `EquivRelOn.toSetoid`, `EquivRelOn.toPartition` |
| Def. 2.5 (``) | `Consistent1`, `ExtProp1`, `Consistent2`, `ExtProp2`, `consistent1_all`, `consistent2_all` |
| Thm. 2.6 (``) | `extendFn1`, `extendFn1_spec`, `extendFn1_unique`, `exists_extProp1`, `existsUnique_extProp1` |
| Thm. 2.7 (``) | `extendFn2`, `extendFn2_spec`, `extendFn2_unique`, `exists_extProp2`, `existsUnique_extProp2` |
| Def. 3.1 (``) | `IsAssoc`, `IsCommut`, `IsTypeSemigroup`, `IsIdentity`, `IsTypeMonoid`, `IsInverse`, `IsInvertible`, `IsTypeGroup`, `IsTypeAbelianGroup`, and Mathlib bridges `toSemigroup`, `toMonoid`, `toGroup`, `toCommGroup`, `isInvertible_iff_isUnit` |
| Prop. 3.2 (``) | `eq_of_isIdentity`, `eq_of_isInverse` |
| Ex. 3.3 (``) | `isTypeMonoid_inter`, `isTypeMonoid_union` |
| Def. 3.4 & Ex. 3.5 (``, ``) | `isTypeMonoid_comp`, `isTypeMonoid_functionEnd`, `compEndMulEquiv` |
| Ex. 3.6 (``) | `isTypeAbelianGroup_int` |
| Def. 3.7 (``) | `Closure1Dep`, `Closure2Dep`, `AssocDep`, `IsDepSemigroup`, `IsDepIdentity`, `IsDepMonoid`, `IsDepInverse1`, `IsDepInverseProp`, `IsDepGroup`, `IsDepGroup.toGroup` |
| Def. 3.8 (``) | `Closure1`, `IsInverse0`, `Closure2`, `AssocOn`, `CommutOn`, `IsSubsetSemigroup`, `IsSubsetIdentity`, `IsSubsetMonoid`, `IsSubsetInverse`, `IsSubsetInverseProp`, `IsSubsetGroup`, `IsSubsetAbelianGroup`, `IsSubsetGroup.toGroup`, `IsSubsetAbelianGroup.toCommGroup` |
| Ex. 3.9 (``) | `invSet`, `monoidInv`, `isSubsetGroup_invSet`, `invSetMulEquivUnits` |
| Lem. 3.10 (``) | `IsTypeGroup.isSubsetGroup_univ`, `IsTypeAbelianGroup.isSubsetAbelianGroup_univ` |
| Lem. 3.11 (``) | `IsDepGroup.isSubsetGroup_extend` |
| Def. 3.12–3.13, Lem. 3.14, Prop. 3.15, Thm. 3.16 (``–``) | `permSet`, `permInv`, `isInverse_permInv`, `isInvertible_comp_iff_mem_permSet`, `permTotalInv`, `isSubsetGroup_permSet`, `permSetMulEquivPerm` |
| Lem. 3.17 (``) | `IsSubsetGroup.{one_mem,assoc_on,mul_assoc_on,inv_mem,mul_one_on,one_mul_on,inverse0_on,mul_inv_on,inv_mul_on,mul_mem}` |
| Prop. 3.18 (``) | `IsSubsetGroup.{eq_inv_mul_of_mul_eq,eq_mul_inv_of_mul_eq,eq_inv_of_mul_eq_one_right,eq_inv_of_mul_eq_one_left,mul_inv_rev_on,inv_inv_on,eq_one_of_mul_self_on,inv_one_on}` |
| Def. 4.1 (``) | `cosetRel`, `IsSubgroupOn`, `IsSubgroupOn.toSubgroup`, `IsSubsetGroup.subgroupOrderIsoIsSubgroupOn` |
| Prop. 4.2 (``) | `IsSubgroupOn.isSubsetGroup`, `IsSubgroupOn.of_subset` |
| Prop. 4.3 (``) | `isSubgroupOn_self`, `isSubgroupOn_singleton_one`, `IsSubgroupOn.inter`, `isSubgroupOn_sInter` |
| Ex. 4.4 (``) | `mZSet`, `isSubgroupOn_mZSet`, `mZSet_eq_zmultiples` |
| Prop. 4.5 (``) | `IsSubgroupOn.equivRelOn_cosetRel` |
| Prop. 4.6 (``) | `IsSubgroupOn.cosetRel_iff_inter_eq` |
| Def. 4.7 (``) | `leftCoset`, `rightCoset`, `setMul₁`, `setMul₂`, `setInv` |
| Lem. 4.8 (``) | `setMul₁_eq_setMul₂`, `setMul₁_eq_image2` |
| Lem. 4.9 (``) | `inv_mem_setInv`, `mul_mem_leftCoset`, `mul_mem_rightCoset`, `mul_mem_setMul₁` |
| Prop. 4.10 (``) | `IsSubgroupOn.leftCoset_eq_cosetRel_inter`, `IsSubgroupOn.leftCoset_eq_iff_cosetRel` |
| Lem. 4.11 (``) | `one_leftCoset`, `rightCoset_one`, `setInv_subset`, `leftCoset_subset`, `rightCoset_subset`, `setInv_leftCoset`, `setInv_rightCoset`, `setMul₁_subset`, `setInv_setMul₁` |
| Prop. 4.12 (``) | `rightCoset_rightCoset_assoc`, `leftCoset_rightCoset_assoc`, `leftCoset_leftCoset_assoc`, `setMul₁_rightCoset_assoc`, `rightCoset_setMul₁_assoc`, `leftCoset_setMul₁_assoc`, `setMul₁_assoc` |
| Prop. 4.13 (``) | `IsSubgroupOn.{setInv_eq_self,setMul₁_self,setInv_setMul₁,setInv_leftCoset,setInv_rightCoset,conj_isSubgroupOn,leftCoset_eq_self_iff}` |
| Thm. 4.14 (``) | `IsSubgroupOn.isSubgroupOn_setMul₁_iff_comm` |
| Def. 5.1 & Prop. 5.2 (``, ``) | `conjElemRel`, `conjSetRel`, `subsSet`, `subgSet`, `IsSubsetGroup.equivRelOn_conjElemRel`, `IsSubsetGroup.equivRelOn_conjSetRel_subsets`, `IsSubsetGroup.equivRelOn_conjSetRel_subgroups` |
| Def. 5.3 (``) | `IsNormalSubgroupOn`, `IsNormalSubgroupOn.normal_toSubgroup`, `isNormalSubgroupOn_iff_normal` |
| Prop. 5.4 (``) | `isNormalSubgroupOn_self`, `isNormalSubgroupOn_singleton_one` |
| Prop. 5.5 (``) | `IsSubsetAbelianGroup.isNormalSubgroupOn` |
| Thm. 5.6 (``) | `isNormalSubgroupOn_sInter_conjugates` |
| Prop. 5.7 & Cor. 5.8 (``, ``) | `IsNormalSubgroupOn.conj_inv_eq_self`, `conj_eq_self_of_conj_inv_eq_self`, `leftCoset_eq_rightCoset_of_conj_eq_self`, `conj_inv_subset_of_leftCoset_eq_rightCoset`, `isNormalSubgroupOn_of_conj_inv_subset`, `isNormalSubgroupOn_tfae`, `isNormalSubgroupOn_iff_leftCoset_eq_rightCoset` |
| Lem. 5.9 (``) | `IsNormalSubgroupOn.setInv_leftCoset`, `IsNormalSubgroupOn.setMul₁_leftCoset` |
| Thm. 5.10 (``) | `IsSubgroupOn.inter_normal_left`, `IsNormalSubgroupOn.setMul₁_comm_subgroup`, `IsNormalSubgroupOn.isSubgroupOn_setMul₁_left` |
| Thm. 5.11 (``) | `IsNormalSubgroupOn.isNormalSubgroupOn_setMul₁`, `IsNormalSubgroupOn.commute_of_inter_eq_singleton` |
| Def. 5.12, Thm. 5.13 & Ex. 5.14 (``, ``) | `quotientGroupSet`, `IsNormalSubgroupOn.isSubsetGroup_quotientGroupSet`, `IsNormalSubgroupOn.quotientGroupSetMulEquiv`, `zmodSet`, `isNormalSubgroupOn_mZSet`, `isSubsetGroup_zmodSet`, `zmodSetMulEquivZMod` |
| Thm. 5.15 (``) | `IsNormalSubgroupOn.correspondence_forward`, `correspondencePreimage`, `IsNormalSubgroupOn.correspondence_backward`, `IsNormalSubgroupOn.exists_correspondence_backward`, `IsNormalSubgroupOn.correspondenceOrderIso`, `IsNormalSubgroupOn.correspondenceOrderIso_symm_eq_comapMk`, `IsNormalSubgroupOn.correspondenceOrderIso_apply_eq_comapMk_symm` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2102_09125'
```
