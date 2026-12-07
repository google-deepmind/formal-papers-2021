# Formalization of *Finite groups which have maximal covers* (`arXiv:2103.10598v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Finite groups which have maximal covers*
- **Author(s)**: Lifang Wang, Lijian An
- **Copyright**: Copyright © 2021 Lifang Wang, Lijian An (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.10598 (`arXiv:2103.10598v1`); arXiv math.GR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the entire mathematical content of *Finite groups which have maximal covers* (`arXiv:2103.10598v1`) in Lean 4 (`v4.36.0`, `module` system), verified unconditionally in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`, custom axioms, or external oracle assumptions.

Two small routine boundary conditions left implicit in prose are stated explicitly as hypotheses in the formalized theorems:

- In Theorem 3.3 (``), the standing Section 3 condition `Group.maxIrredundantCoverSize G < Nat.card G - 1` (noted in the preprint just before Proposition 3.2) is made explicit in `nonempty_mulEquiv_dihedralGroup_of_maxOrder_eq`.
- In Theorem 4.1(1) (``), the index bound `1 ≤ n` in `Multiplicative (Fin n → ZMod 2)` excludes the trivial group `n = 0`, where `λ = 1 = |G| ≠ |G| - 1`.

## Mathematical Definitions & Structure

For a group $G$, let $\lambda(G)$ (`Group.maxIrredundantCoverSize G`) denote the maximum cardinality of a finite irredundant subgroup cover of $G$, and let $o(g_1)$ (`Monoid.maxOrder G`) denote the maximum element order of $G$. For finite $G$, Rogério's theorem (`Group.maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups`) identifies $\lambda(G)$ with the number of maximal cyclic subgroups of $G$.

### Module & Theorem Mapping

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Lemma 2.1 (``) | [Preliminaries.lean](Papers/arxiv_2103_10598/Preliminaries.lean) | `maximalCyclicSubgroups_isIrredundantSubgroupCover_and_maxIrredundantCoverSize_eq`, `isIrredundantSubgroupCover_range_zpowers_and_maxIrredundantCoverSize_eq` |
| Section 2, Lemma 2.2 (``) | [Preliminaries.lean](Papers/arxiv_2103_10598/Preliminaries.lean) | `maxIrredundantCoverSize_subgroup_le`, `maxIrredundantCoverSize_quotient_le`, `sInf_maximalCyclicSubgroups_eq_maximalCyclicCore`, `maxIrredundantCoverSize_quotient_sInf_maximalCyclicSubgroups` |
| Section 2, Lemma 2.3 (``) | [Preliminaries.lean](Papers/arxiv_2103_10598/Preliminaries.lean) | `maxIrredundantCoverSize_zmod_prod_zmod_pow`, `maxIrredundantCoverSize_dihedralGroup`, `maxIrredundantCoverSize_quaternionGroup_two_pow` |
| Section 2, Lemma 2.4 (``) | [Preliminaries.lean](Papers/arxiv_2103_10598/Preliminaries.lean) | `maxIrredundantCoverSize_dihedralGroup_four_prod_zmod_two` (`λ(D₈ × C₂) = 12`) |
| Section 2, Lemma 2.5 (``) | [Preliminaries.lean](Papers/arxiv_2103_10598/Preliminaries.lean) | `mul_inv_pow_eq_of_isPGroup`, `mul_sq_eq_mul_rightComm_of_sq_eq_one`, `mul_inv_pow_eq_of_rightComm_mem_center`, `metabelianCommProd_prime_eq` |
| Section 3, Proposition 3.1 (``) | [Properties.lean](Papers/arxiv_2103_10598/Properties.lean) | `maxOrder_eq_two_iff`, `maxIrredundantCoverSize_add_card_order_three_of_maxOrder_eq_three`, `maxIrredundantCoverSize_eq_of_maxOrder_eq_three` |
| Section 3, Proposition 3.2 (``) | [Properties.lean](Papers/arxiv_2103_10598/Properties.lean) | `maxOrder_le_sub_maxIrredundantCoverSize_add_one`, `orderOf_le_sub_maxIrredundantCoverSize_add_one`, `maxIrredundantCoverSize_add_card_sub_one_le_natCard` |
| Section 3, Theorem 3.3 (``) | [Properties.lean](Papers/arxiv_2103_10598/Properties.lean) | `maximalCyclicSubgroup_card_eq_two_of_maxOrder_eq`, `nonempty_mulEquiv_dihedralGroup_of_maxOrder_eq` |
| Section 3, Proposition 3.4 & `o(g₁) = 5` obstruction (``) | [Properties.lean](Papers/arxiv_2103_10598/Properties.lean) | `maxIrredundantCoverSize_add_mul_sub_two_add_one_le`, `maxIrredundantCoverSize_le_sub_mul_sub_two_sub_one`, `not_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_five` |
| Section 3, Theorem 3.5 (``) & Remark | [arxiv-2103.10598.lean](Papers/arxiv_2103_10598/Umbrella.lean) | `isSolvable_of_maxIrredundantCoverSize_eq_sub`, `isSupersolvable_of_maxIrredundantCoverSize_eq_sub`, `alternatingGroup_fin_four_sub_five_not_isSupersolvable` |
| Section 4, Theorem 4.1 (``) | [ClassificationSmall.lean](Papers/arxiv_2103_10598/ClassificationSmall.lean) | `maxIrredundantCoverSize_eq_sub_one_iff`, `dihedralThree_mulEquiv_permFinThree`, `maxIrredundantCoverSize_eq_sub_two_iff` |
| Section 4, Theorem 4.2 (``) | [ClassificationSmall.lean](Papers/arxiv_2103_10598/ClassificationSmall.lean) | `maxIrredundantCoverSize_eq_sub_three_iff` |
| Section 4, Theorem 4.3 (``) | [ClassificationSmall.lean](Papers/arxiv_2103_10598/ClassificationSmall.lean) | `maxIrredundantCoverSize_eq_sub_four_iff` (including symplectic commutator reduction for non-abelian `2`-groups of exponent `4`) |
| Section 4, Lemma 4.4 (``) | [ClassificationFive.lean](Papers/arxiv_2103_10598/ClassificationFive.lean) | `maxOrder_eq_three_or_four_or_six_of_maxIrredundantCoverSize_eq_sub_five` |
| Section 4, Lemma 4.5 (``) | [ClassificationFive.lean](Papers/arxiv_2103_10598/ClassificationFive.lean) | `classification_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_three` ($A_4$, $C_3 \times C_3$, $\mathrm{Dih}(C_3 \times C_3)$) |
| Section 4, Lemma 4.6 (``) | [ClassificationFive.lean](Papers/arxiv_2103_10598/ClassificationFive.lean) | `classification_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_four` ($Q_8$) |
| Section 4, Lemma 4.7 (``) | [ClassificationFive.lean](Papers/arxiv_2103_10598/ClassificationFive.lean) | `classification_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_six` ($C_6$, $D_{12}$) |
| Section 4, Theorem 4.8 (``) | [ClassificationFive.lean](Papers/arxiv_2103_10598/ClassificationFive.lean) | `maxIrredundantCoverSize_eq_sub_five_iff`, `maxIrredundantCoverSize_alternatingGroup_fin_four`, `maxIrredundantCoverSize_generalizedDihedral_zmod_three_prod` |

All declarations in this formalization live in `namespace Papers.arxiv_2103_10598`.
