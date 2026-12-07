# Towards a Singular Value Decomposition and spectral theory for all rings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ran Gutin, *"Towards a Singular Value Decomposition and spectral theory for all rings"* (`arXiv:2112.10247v1`, `svds_via_monoids.tex`).

## Source & Attribution

- **Title**: *Towards a Singular Value Decomposition and spectral theory for all rings*
- **Author(s)**: Ran Gutin
- **Copyright**: Copyright © 2021 Ran Gutin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.10247 (`arXiv:2112.10247`, pinned version `arXiv:2112.10247v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2112_10247.lean`: Umbrella re-export module for all 16 submodules.
- `Papers/arxiv_2112_10247/Defs.lean`: Direct-sum matrix monoids `Mat R`, `Sq R`, `Herm R`, degenerate blocks `0_{1,0}`, `0_{0,1}`, singletons, and padding properties (§§1.2, 2).
- `Papers/arxiv_2112_10247/Quotients.lean`: Unitary matrices (`IsUnitaryMatrix`), relations `∼_UE` (`Mat.UnitaryEquiv`), `∼_US` (`Herm.UnitarySim`), `∼_S` (`Sq.Similar`), quotient abelian monoids `MatBar R`, `HermBar R`, `SqBar R`, and dimension homomorphisms (§2).
- `Papers/arxiv_2112_10247/FreeMonoids.lean`: Functorial maps (`Sq.map`, `SqBar.map`, `Herm.map`, `HermBar.map`, `Mat.map`, `MatBar.map`), free abelian monoid characterization (`IsFreelyGeneratedBy`, `IsFreeAbelianMonoid`), uniqueness of atomic generators (`eq_atoms_of_isFreelyGeneratedBy`, `existsUnique_isFreelyGeneratedBy_of_isFreeAbelianMonoid`), and the multiplicative monoid `ℕ+` example (§§2–3).
- `Papers/arxiv_2112_10247/StarRings.lean`: Concrete `*-ring` carriers (`TrivialStar`, `SwapProd`, `SwapOpProd`, `ConjDualNumber`, `Row8Ring`) and embedding `Row8Ring.toDualQuat` onto `span_ℝ(1, i, εj, εk) ⊂ ℍ[ε]/(ε²)` (§§1–4).
- `Papers/arxiv_2112_10247/Theorem1And2.lean`: Theorem 1 disproofs and sharp Krull–Schmidt repair, Theorem 2 (commutative and non-commutative) and naturality remark, and Section 5 Meta-conjectures 1–2 with counterexamples (§§4–5).
- `Papers/arxiv_2112_10247/BasicRings.lean`: Theorems 3 & 4 Rows 1–3 (`0`, `ℝ`, `ℂ`), including the §1.2 `2 × 3` complex example and Theorem 4 Rows 2–3 disproofs and sharp repairs (§§1.2, 4).
- `Papers/arxiv_2112_10247/IntegerSymmetric.lean`: Theorem 4 Row 9 (`HermBar ℤ`, signed permutation unitaries and connected support graphs) (§4).
- `Papers/arxiv_2112_10247/ComplexDoubleChain.lean`: Theorem 3 Row 6 contragredient generator families and graded Fitting/Jordan chain decomposition (§4).
- `Papers/arxiv_2112_10247/ComplexDouble.lean`: Completion of Theorem 3 Row 6 (`MatBar (SwapProd ℂ)`).
- `Papers/arxiv_2112_10247/ComplexSymmetric.lean`: Jordan classification of `SqBar ℂ`, Theorem 4 Row 6 disproof and sharp repairs (`HermBar (SwapProd ℂ)`), and Theorem 4 Row 10 (Gantmacher's theorem for `HermBar (TrivialStar ℂ)`) (§4).
- `Papers/arxiv_2112_10247/Quaternions.lean`: Theorem 4 Row 7 disproof and sharp repair (`HermBar (Quaternion ℝ)`) and Theorem 3 Row 7 (`MatBar (Quaternion ℝ)`) (§4).
- `Papers/arxiv_2112_10247/DualNumbersTrivial.lean`: Theorem 4 Row 4 disproof and sharp repair (`HermBar (TrivialStar (DualNumber ℝ))`) (§4).
- `Papers/arxiv_2112_10247/DualNumbersTrivialSVD.lean`: Theorem 3 Row 4 (`MatBar (TrivialStar (DualNumber ℝ))`) (§§1.2, 4).
- `Papers/arxiv_2112_10247/DualNumbersConj.lean`: Theorem 4 Row 5 obstructions/disproof and sharp repair (`HermBar ConjDualNumber`) and Theorem 3 Row 5 (`MatBar ConjDualNumber`) (§§1.2, 4).
- `Papers/arxiv_2112_10247/DualQuaternionSubalgebra.lean`: Theorem 3 Row 8 literal disproof and Theorem 4 Row 8 literal disproof and sharp repairs (`HermBar Row8Ring`) (§4).
- `Papers/arxiv_2112_10247/DualQuaternionSubalgebraSVD.lean`: Repaired Theorem 3 Row 8 (`MatBar Row8Ring`) (§4).

## TeX-to-Lean Correspondence

| Paper Item | Source (`svds_via_monoids.tex`) | Lean Declaration(s) |
| --- | --- | --- |
| §1.2 Complex `2 × 3` SVD example | lines 122–132 | `example_sec1_complex_2x3`, `Mat.add_zeroZeroOne_padding`, `Mat.add_zeroOneZero_padding` |
| §2 Matrix monoids & quotient monoids | lines 205–258 | `Mat`, `Sq`, `Herm`, `IsUnitaryMatrix`, `Mat.UnitaryEquiv`, `Herm.UnitarySim`, `Sq.Similar`, `MatBar`, `HermBar`, `SqBar` |
| §2 Functoriality of the six monoid families | lines 265–268 | `Sq.map`, `SqBar.map`, `Herm.map`, `HermBar.map`, `Mat.map`, `MatBar.map` |
| §3 Free abelian monoids, unique atoms, `(ℕ+, ×)` | lines 259–290 | `IsFreelyGeneratedBy`, `IsFreeAbelianMonoid`, `existsUnique_isFreelyGeneratedBy_of_isFreeAbelianMonoid`, `posNatMulFreeAbelianEquiv`, `isFreeAbelianMonoid_posNatMul` |
| §4 Theorem 1 (Artinian `SqBar R`, disproof & repair) | lines 295–305 | `theorem_1_disproof`, `not_isFreeAbelianMonoid_sqBar_zmod2_prod`, `not_isFreeAbelianMonoid_sqBar_matrix_two_real`, `isFreeAbelianMonoid_sqBar_of_isArtinianRing_of_proj_free`, `isFreeAbelianMonoid_sqBar_of_commArtinianLocal`, `isFreeAbelianMonoid_sqBar_of_divisionRing`, `isFreeAbelianMonoid_sqBar_dualNumber_real`, `isFreeAbelianMonoid_sqBar_quaternion_real` |
| §4 Theorem 2 & Remark (`HermBar (R ⊕ R, swap) ≃+ SqBar R`) | lines 306–343 | `not_star_mul_swap_matrix_two`, `hermBarSwapProdEquivSqBar`, `theorem_2_naturality_comm`, `hermBarSwapOpProdEquivSqBar`, `theorem_2_naturality_general` |
| §4 Theorem 3 Row 1 (`0, z* = z`) | line 353 | `theorem_3_row1` |
| §4 Theorem 3 Row 2 (`ℝ, z* = z`) | lines 355–356 | `theorem_3_row2` |
| §4 Theorem 3 Row 3 (`ℂ, conj`) | lines 358–359 | `theorem_3_row3` |
| §4 Theorem 3 Row 4 (`ℝ[ε]/(ε²), z* = z`) | lines 361–362, 412–420 | `theorem_3_row4` |
| §4 Theorem 3 Row 5 (`ℝ[ε]/(ε²), (a+bε)* = a-bε`) | lines 364–366, 421–423 | `theorem_3_row5` |
| §4 Theorem 3 Row 6 (`ℂ ⊕ ℂ, swap`) | lines 368–369, 425 | `theorem_3_row6`, `theorem3Row6Generators`, `not_isFreelyGeneratedBy_theorem3Row6_with_zero` |
| §4 Theorem 3 Row 7 (`ℍ, conj`) | lines 371–372, 427 | `theorem_3_row7` |
| §4 Theorem 3 Row 8 (`span(1, i, εj, εk) ⊂ ℍ[ε]/(ε²)`) | lines 374–380, 429 | `theorem_3_row8_disproof`, `theorem_3_row8_repaired`, `theorem_3_row8_repaired_canon` |
| §4 Theorem 4 Row 1 (`0, z* = z`) | line 440 | `theorem_4_row1` |
| §4 Theorem 4 Row 2 (`ℝ, z* = z`) | lines 441–442 | `theorem_4_row2_disproof`, `theorem_4_row2_repaired` |
| §4 Theorem 4 Row 3 (`ℂ, conj`) | lines 443–444 | `theorem_4_row3_disproof`, `theorem_4_row3_repaired` |
| §4 Theorem 4 Row 4 (`ℝ[ε]/(ε²), z* = z`) | lines 445–446, 476 | `theorem_4_row4_disproof`, `theorem_4_row4_repaired` |
| §4 Theorem 4 Row 5 (`ℝ[ε]/(ε²), (a+bε)* = a-bε`) | lines 447–449, 478 | `theorem_4_row5_not_hermitian`, `theorem_4_row5_disproof`, `theorem_4_row5_repaired` |
| §4 Theorem 4 Row 6 (`ℂ ⊕ ℂ, swap`) | lines 450–451, 480 | `theorem_4_row6_disproof`, `theorem_4_row6_repaired`, `theorem_4_row6_repaired_polar` |
| §4 Theorem 4 Row 7 (`ℍ, conj`) | lines 452–453, 482 | `theorem_4_row7_disproof`, `theorem_4_row7_repaired` |
| §4 Theorem 4 Row 8 (`span(1, i, εj, εk) ⊂ ℍ[ε]/(ε²)`) | lines 454–457, 484 | `theorem_4_row8_disproof`, `theorem_4_row8_repaired`, `theorem_4_row8_repaired_canon` |
| §4 Theorem 4 Row 9 (`ℤ, z* = z`) | lines 458, 486–493 | `isUnitaryMatrix_int_iff_signedPerm`, `isAtom_hermBar_int_iff`, `theorem_4_row9`, `isFreeAbelianMonoid_hermBar_int` |
| §4 Theorem 4 Row 10 (`ℂ, z* = z`) | lines 459, 495 | `hermBarComplexTrivialStarEquivSqBar`, `theorem_4_row10` |
| §5 Meta-conjectures 1–2 | lines 498–519 | `MetaConjecture1`, `MetaConjecture2`, `not_metaConjecture1_real_prod_trivialStar`, `not_metaConjecture2_real_prod_trivialStar` |

## Formalization Notes

Every statement discrepancy encountered in `svds_via_monoids.tex` (`arXiv:2112.10247v1`) is repairable (disproved in its literal form and proved in its sharp repaired form):

1. **Theorem 1** (`svds_via_monoids.tex:295-296`, `arXiv:2112.10247v1`): The statement that `SqBar R` is a free abelian monoid for every Artinian ring `R` fails for Artinian rings possessing non-free finitely generated projective modules, such as `ZMod 2 × ZMod 2` and `M₂(ℝ)` (`not_isFreeAbelianMonoid_sqBar_zmod2_prod`, `not_isFreeAbelianMonoid_sqBar_matrix_two_real`, `theorem_1_disproof`). Under the additional hypothesis that `R` has invariant basis number and every direct summand of `Fin n → R` is free (`isFreeAbelianMonoid_sqBar_of_isArtinianRing_of_proj_free`), `SqBar R` is indeed a free abelian monoid—covering all commutative Artinian local rings, division rings, `DualNumber ℝ`, and `Quaternion ℝ`.
2. **Theorem 2** (`svds_via_monoids.tex:306-317`, `arXiv:2112.10247v1`): The map `(a, b) ↦ (b, a)` on `R × R` fails to be an anti-automorphism when `R` is non-commutative (`not_star_mul_swap_matrix_two`). Replacing `R × R` by `R × Rᵐᵒᵖ` with `(a, op b)* = (b, op a)` (`SwapOpProd R`) recovers the full non-commutative isomorphism `hermBarSwapOpProdEquivSqBar` and naturality (`theorem_2_naturality_general`), while `hermBarSwapProdEquivSqBar` and `theorem_2_naturality_comm` capture the commutative case.
3. **Theorem 3 Row 6** (`svds_via_monoids.tex:368-369`, `arXiv:2112.10247v1`): The notation `m ∈ ℕ` in the table must be read as positive integers `0 < m` (since `0_{1,0}, 0_{0,1}` are listed separately and `m = 0` introduces the empty `0 × 0` monoid identity `0` into the generating set, `not_isFreelyGeneratedBy_theorem3Row6_with_zero`).
4. **Theorem 3 Row 8 & Theorem 4 Row 8** (`svds_via_monoids.tex:374-380, 454-457`, `arXiv:2112.10247v1`): The side condition `δ ^ 2 = 0` on the `2 × 2` generator block allows `δ = 0`, producing the reducible block `[x] ⊕ [x]` inside the purported generating set (`theorem_3_row8_disproof`, `theorem_4_row8_disproof`). Requiring `δ ≠ 0` (equivalently `δ = yεj` with `y > 0`) repairs Theorem 3 Row 8 (`theorem_3_row8_repaired`), while Theorem 4 Row 8 additionally requires all `x ∈ ℝ` (`theorem_4_row8_repaired`).
5. **Theorem 4 Rows 2, 3, 4, 7** (`svds_via_monoids.tex:441-446, 452-453`, `arXiv:2112.10247v1`): The generating sets listed for `HermBar ℝ`, `HermBar ℂ`, `HermBar (ℝ[ε]/(ε²), z* = z)`, and `HermBar ℍ` omit negative real eigenvalues such as `[-1]` (and `y < 0` in `[yε]` for Row 4). Disproved in `theorem_4_row2_disproof`, `theorem_4_row3_disproof`, `theorem_4_row4_disproof`, and `theorem_4_row7_disproof`, and repaired over full real parameters in `theorem_4_row2_repaired`, `theorem_4_row3_repaired`, `theorem_4_row4_repaired`, and `theorem_4_row7_repaired`.
6. **Theorem 4 Row 5** (`svds_via_monoids.tex:447-449`, `arXiv:2112.10247v1`): Under `(a + bε)* = a - bε`, `[yε]` (`y > 0`) is not self-adjoint (`theorem_4_row5_not_hermitian`), and the remaining listed blocks still omit `x ≤ 0` (`theorem_4_row5_disproof`). Repaired to `{[x] : x ∈ ℝ} ∪ {[[x, -yε], [yε, x]] : x ∈ ℝ, y > 0}` (`theorem_4_row5_repaired`).
7. **Theorem 4 Row 6** (`svds_via_monoids.tex:450-451`, `arXiv:2112.10247v1`): Restricting `θ ∈ [0, π)` in `r e^{iθ}` omits negative real eigenvalues (`theorem_4_row6_disproof`). Repaired over all `λ ∈ ℂ` (equivalently `r ≥ 0`, `θ ∈ [0, 2π)`) with `0 < m` (`theorem_4_row6_repaired`, `theorem_4_row6_repaired_polar`).
8. **Section 5 Meta-conjectures 1 & 2** (`svds_via_monoids.tex:498-508`, `arXiv:2112.10247v1`): Explicitly presented in the paper as conjectural on a large class of rings (not all rings); formalized as `MetaConjecture1` and `MetaConjecture2`, with concrete counterexamples showing `TrivialStar (ℝ × ℝ)` does not satisfy either (`not_metaConjecture1_real_prod_trivialStar`, `not_metaConjecture2_real_prod_trivialStar`).
