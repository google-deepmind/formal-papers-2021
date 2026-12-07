# Formalization of `arXiv:2105.08394v2` (*The slice rank of a direct sum*)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of W. T. Gowers, *The slice rank of a direct sum* (`arXiv:2105.08394v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using the shared `PaperLib` tensor slice-rank library (`PaperLib.LinearAlgebra.PiTensorProduct.SliceRank`) and cap-set monomial counting (`PaperLib.Combinatorics.Additive.CapSet`).

## Source & Attribution

- **Title**: *The slice rank of a direct sum*
- **Author(s)**: W. T. Gowers
- **Copyright**: Copyright © 2021 W. T. Gowers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.08394 (`arXiv:2105.08394v2`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- **`PaperLib.LinearAlgebra.PiTensorProduct.SliceRank`**: Paper-independent slice rank (`IsSliceRankAtMostOne`, `HasSliceRankAtMost`, `sliceRank`), coordinate slice rank (`coordSliceRank`), partition rank (`partitionRank`), Segre tensor rank comparison (`sliceRank_le_tensorRank`), and Tao's antichain slice-cover theorem (`coordSliceRank_eq_minCoordSliceCover_of_isAntichain`).
- **`Papers.arxiv_2105_08394.Defs`**: Coordinate and module direct sums (`coordDirectSum`, `coordIndexedDirectSum`, `tensorDirectSum`), multi-block projections (`multiBlockComp`), block upper-triangularity (`IsBlockUpperTriangular`), diagonal tensors (`IsDiagonalTensor`), Kronecker products (`coordKronecker`, `coordKroneckerPow`), and block-slice restrictions (`coordBlockSlice`, `coordBlockSubsetRestrict`, `IsPartialBlockSliceSet`, `IsMaximalBlock`).
- **`Papers.arxiv_2105_08394.DirectSum`**: Sawin–Tao dual-subspace characterization (`hasSliceRankAtMost_iff_exists_dual_subspaces`), Gaussian echelon and dual splitting (`dual_subspace_split_option1/2`), asymmetric block-projection bound (`sliceRank_add_le_of_multiBlockComp_eq_zero`), additivity of slice rank under direct sums (`sliceRank_tensorDirectSum`, `coordSliceRank_coordDirectSum`, `coordSliceRank_coordIndexedDirectSum`), block upper-triangular corollary (`sliceRank_sum_le_of_isBlockUpperTriangular`), Tao's diagonal tensor lemma (`coordSliceRank_of_isDiagonalTensor`, `coordSliceRank_threeTensor_of_diagonal_tao`), and diagonal Kronecker multiplicativity (`coordSliceRank_coordKronecker_of_isDiagonalTensor`).
- **`Papers.arxiv_2105_08394.ThreeTensorLinAlg`**: Section 3 linear-algebra foundations — simultaneous linear independence (`exists_simultaneous_linearIndependent_prod/add`), basis rewriting (`exists_sum_slice_eq_of_span_eq`), block normal form (`IsThreeTensorDecomp`, `exists_normalForm_threeTensorDecomp`), and off-diagonal coordinate containment (`coord3_mem_submodule_{third,second,first}`).
- **`Papers.arxiv_2105_08394.ThreeTensorProof`**: Section 3 alternative elementary proof of direct-sum additivity for 3-tensors (`IsThreeTensorBlockDiag`, `blockRestrict2_{b,d,f}_eq_of_blockDiag`, `coordSliceRank_blockRestrict3_le_min_of_extremeCase`, `coordSliceRank_coordDirectSum_threeTensor_alt`).
- **`Papers.arxiv_2105_08394.ExamplesAndRemarks`**: Section 1 $3 \times 3 \times 3$ Levi-Civita tensor (`leviCivita3`, `coordSliceRank_leviCivita3`, `leviCivitaDirectSumContract_rank_le_of_ortho_stdBasis`) and non-trivial alternating matrix subspace (`not_isTrivialLowRankMatrixSubspace_leviCivita`), plus Section 4 Kronecker super-/sub-multiplicativity (`coordSliceRank_matMulTensor`, `coordSliceRank_kronecker_dirSliceTensor01_gt`, `coordSliceRank_coordKroneckerPow_four_lt`, `coordSliceRank_coordKroneckerPow_zeroSumIndicator3_decay`) and block-slice covering bounds (`coordSliceRank_le_sum_of_partialBlockSlice_cover`, `coordSliceRank_le_of_three_planes_cover`, `threePlanesTensor_strict_improvement`).
