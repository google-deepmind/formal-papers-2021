# Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang, *Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory* (`arXiv:2108.08159v2`, staged source `HieuVuHoa_Ver10.tex`).

## Formalization Notes

Source: Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang, *Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory*, `arXiv:2108.08159v2` (staged source `HieuVuHoa_Ver10.tex`).

None.

## Source & Attribution

- **Title**: *Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory*
- **Author(s)**: Hieu Ha Van, Vu Le Anh, Hoa Duong Quang
- **Copyright**: Copyright © 2021 Hieu Ha Van, Vu Le Anh, Hoa Duong Quang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.08159v2 (`arXiv:2108.08159v2`, staged source `HieuVuHoa_Ver10.tex`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, and remark in the compiled paper `HieuVuHoa_Ver10.tex` is formalized and proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. All declarations in this formalization live inside `namespace Papers.arxiv_2108_08159` and build directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`LieAlgebra.derivedSeries`, `LieAlgebra.center`, `TauCeti.LieAlgebra.kirillovForm`, `TauCeti.LieAlgebra.lieAnnihilator`, `TauCeti.LieAlgebra.AffineLine`, `TauCeti.heisenberg`, and simultaneous Schur triangularization).

## Paper-to-Module Map

| Source Section / Item (`HieuVuHoa_Ver10.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 Definition 2.1; Definition 2.2; Proposition 2.3 | `Papers.arxiv_2108_08159.CoadjointOrbit` | `coadjointOrbit`, `coadjointOrbitGroupDim`, `coadjointOrbitDim`, `coadjointOrbitDim_eq_rank_toMatrix_kirillovForm`, `even_coadjointOrbitDim` |
| §2 Definition 2.4; Propositions 2.5–2.6; Remark 3.7(1) | `Papers.arxiv_2108_08159.MDAlgebras` | `IsMDAlgebra`, `IsMDkAlgebra`, `IsMDkNAlgebra`, `IsSMDAlgebra`, `IsMDGroup`, `IsMDAlgebra.isLieAbelian_derivedSeries_two`, `IsStepSolvable`, `isMDAlgebra_of_finrank_lt_four` |
| §2 Proposition 2.7 | `Papers.arxiv_2108_08159.Triangularization` | `exists_mem_unitaryGroup_forall_inv_mul_mul_isUpperTriangular`, `exists_mem_orthogonalGroup_forall_blockTriangular_of_commute` |
| §3.1 Lemma 3.3 | `Papers.arxiv_2108_08159.CommutingPencils` | `exists_isUnit_sum_smul_of_commute_isUpperTriangular`, `exists_isUnit_sum_smul_of_commute_isUpperTriangular_finset`, `finrank_le_two_of_commute_of_finrank_eq_two` |
| §3.1 Theorems 3.1 & 3.5 | `Papers.arxiv_2108_08159.Decomposable` | `IsDecomposable`, `IsIndecomposable`, `isDecomposable_and_isMDkAlgebra_iff`, `IsMDkNAlgebra.finrank_derivedSeries_two_le`, `IsMDkAlgebra.quotient_derivedSeries_two` |
| §3.1 Theorem 3.2 | `Papers.arxiv_2108_08159.SemidirectStructure` | `adDerivedOneHom`, `IsMDkNAlgebra.iSup_range_adDerivedOne_eq_top`, `exists_bijective_adDerivedOne_of_isStepSolvable_one`, `IsMDkNAlgebra.semiDirectSum_of_isStepSolvable_one` |
| §3.1 Eq. (3.16) & Theorem 3.4 | `Papers.arxiv_2108_08159.KirillovRankStructure` | `coadjointOrbitDim_eq_two_mul_finrank_span_of_isStepSolvable_one`, `IsMDkNAlgebra.finrank_range_adDerivedOne_bounds_and_iffs` |
| §3.2 Target Lie Algebras ($\mathfrak{h}_{2m+1}$, $\mathfrak{s}_{5,45}$, $\mathfrak{aff}(\mathbb{R})$, $\mathfrak{aff}(\mathbb{C})$) | `HeisenbergModel`, `S545Model`, `AffineModels`, `ModelMDProperties` | `OddHeisenberg`, `S545`, `affRealBasis`, `affComplexBasis`, `s545QuotientDerivedTwoLieEquiv`, `isMDkNAlgebra_oddHeisenberg`, `isMDkNAlgebra_s545` |
| §3.2 Theorem 3.6 Cases 1–3 | `HeisenbergCase`, `S545Case` | `nonempty_lieEquiv_oddHeisenberg_of_finrank_derivedSeries_one_eq_one`, `false_of_isStepSolvable_one_of_finrank_derivedSeries_one_ge_two`, `nonempty_lieEquiv_s545_of_not_isLieAbelian_derivedSeries_one` |
| §3.2 Theorem 3.6 & Remark 3.7(2) | `Papers.arxiv_2108_08159.Classification` | `nonempty_lieEquiv_oddHeisenberg_or_s545`, `isIndecomposable_and_isMDkNAlgebra_sub_one_iff`, `nonempty_lieEquiv_affReal_prod_real_or_affComplex_prod_real`, `isDecomposable_and_isMDkNAlgebra_sub_one_iff` |
