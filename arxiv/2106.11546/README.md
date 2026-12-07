# Isometries and Hermitian Operators on Spaces of Vector-Valued Lipschitz Maps

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shiho Oi, *"Isometries and hermitian operators on spaces of vector-valued Lipschitz maps"* (`arXiv:2106.11546v2`, `main.tex`).

## Source & Attribution

- **Title**: *ISOMETRIES AND HERMITIAN OPERATORS ON SPACES OF VECTOR-VALUED LIPSCHITZ MAPS*
- **Author(s)**: Shiho Oi
- **Copyright**: Copyright © 2023 Shiho Oi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.11546 (`arXiv:2106.11546v2`); DOI: https://doi.org/10.1017/s1474748023000415; Journal of the Institute of Mathematics of Jussieu (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [Papers/arxiv_2106_11546.lean](Papers/arxiv_2106_11546/): Root entrypoint exporting all paper modules.
- [Defs.lean](Papers/arxiv_2106_11546/Defs.lean): Shared definitions (`wx`, `es`, `unitBall`, `tildeExtend`, `gammaMap`, `gammaEmbed`, `peakSet`, `tSetSlice`, `IsFactorCStarAlgebra`, `mulLeftConst`, `liftDerivation`) and `1 ⊗ e = const e`.
- [HermitianOperators.lean](Papers/arxiv_2106_11546/HermitianOperators.lean): Section 2 peak sets, Stone–Čech de Leeuw semi-inner product, `lemma_tako`, `inducedOp`, and the complete characterization `theorem_hermitian`.
- [TSetExtension.lean](Papers/arxiv_2106_11546/TSetExtension.lean): Section 3 Myers T-sets, slice characterization `prop_3_1`, `lemma_zerotozero`, and weighted-composition extension `prop_3_6`.
- [Isometries.lean](Papers/arxiv_2106_11546/Isometries.lean): Section 4 & Section 1 `theorem_Si`, `prop_0`, `prop_iti`, `lemma_1`–`lemma_4`, `theorem_isometrydd`, `theorem_matrix_isometry`, and the concrete witness `matrixTwo_bool_transpose_isometry_witness`.

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2106_11546`) | Module |
| --- | --- | --- |
| Sec. 1, Theorem 3.3 in `[hermitian1]` (`L211–222`) | `theorem_matrix_isometry`, `isFactorCStarAlgebra_matrix` | [Isometries.lean](Papers/arxiv_2106_11546/Isometries.lean) |
| Sec. 1 & Sec. 4, Theorem `\ref{isometrydd}` (`L227–232`, `L1098–1127`) | `theorem_isometrydd`, `theorem_isometrydd_equiv` | [Isometries.lean](Papers/arxiv_2106_11546/Isometries.lean) |
| Sec. 1.3 (`L277–289`) | `unitBall`, `es`, `tensor_one` | [Defs.lean](Papers/arxiv_2106_11546/Defs.lean) |
| Sec. 2 (`L372–379`) | `wx`, `tildeExtend`, `gammaMap`, `gammaEmbed`, `peakSet` | [Defs.lean](Papers/arxiv_2106_11546/Defs.lean) |
| Sec. 2, Lemma `\ref{empty}` (`L381–383`) | `lemma_empty`, `peakChoice` | [HermitianOperators.lean](Papers/arxiv_2106_11546/HermitianOperators.lean) |
| Sec. 2, Eq. `\eqref{choice}` (`L394–403`) | `psiSemiInnerProduct`, `isSemiInnerProduct_psiSemiInnerProduct` | [HermitianOperators.lean](Papers/arxiv_2106_11546/HermitianOperators.lean) |
| Sec. 2, Lemma `\ref{tako}` (`L405–411`) | `lemma_tako`, `inducedOp`, `isHermitianOperator_inducedOp` | [HermitianOperators.lean](Papers/arxiv_2106_11546/HermitianOperators.lean) |
| Sec. 2, Theorem `\ref{hermitian}` (`L470–476`) | `theorem_hermitian` | [HermitianOperators.lean](Papers/arxiv_2106_11546/HermitianOperators.lean) |
| Sec. 3, Def. & Lemmas `\ref{mreal}`, `\ref{isop}` (`L688–701`) | `isTSet_iff`, `lemma_mreal`, `lemma_isop`, `lemma_isop_complex` | [TSetExtension.lean](Papers/arxiv_2106_11546/TSetExtension.lean) |
| Sec. 3, Slice `S(x, U, T)` & Lemma `\ref{3.4m}` (`L706–713`) | `tSetSlice`, `lemma_3_4m`, `lemma_3_4m_fin` | [Defs.lean](Papers/arxiv_2106_11546/Defs.lean), [TSetExtension.lean](Papers/arxiv_2106_11546/TSetExtension.lean) |
| Sec. 3, Proposition `\ref{3.1}` (`L735–737`) | `prop_3_1` | [TSetExtension.lean](Papers/arxiv_2106_11546/TSetExtension.lean) |
| Sec. 3, Proposition `\ref{3.6}` & Lemma `\ref{zerotozero}` (`L755–770`) | `lemma_zerotozero`, `prop_3_6`, `prop_3_6_of_surjective` | [TSetExtension.lean](Papers/arxiv_2106_11546/TSetExtension.lean) |
| Sec. 4, `$*$-derivation` (`L873–882`) | `isStarDerivation_map_one` | [Isometries.lean](Papers/arxiv_2106_11546/Isometries.lean) |
| Sec. 4, Theorem `\ref{Si}` (`L889–892`) | `theorem_Si` | [Isometries.lean](Papers/arxiv_2106_11546/Isometries.lean) |
| Sec. 4, Definition `\ref{hel}` (`L895–904`) | `mulLeftConst`, `liftDerivation` | [Defs.lean](Papers/arxiv_2106_11546/Defs.lean) |
| Sec. 4, Proposition `\ref{0}` (`L906–911`) | `prop_0` | [Isometries.lean](Papers/arxiv_2106_11546/Isometries.lean) |
| Sec. 4, Proposition `\ref{iti}` (`L942–944`) | `prop_iti` | [Isometries.lean](Papers/arxiv_2106_11546/Isometries.lean) |
| Sec. 4, Lemmas `\ref{1}`–`\ref{4}` (`L950–1032`) | `lemma_1`, `psi0`, `lemma_2`, `psi`, `lemma_3`, `lemma_4` | [Isometries.lean](Papers/arxiv_2106_11546/Isometries.lean) |

## Reusable Library Modules

Supporting domain theories formalized independently in `PaperLib/`:

- `PaperLib.Analysis.Normed.HermitianOperator`: Hermitian operators on complex normed spaces via spatial numerical ranges, Lumer–Giles semi-inner products, and one-parameter exponential groups.
- `PaperLib.Analysis.Normed.MyersTSet`: Myers T-sets, Zorn existence, cone properties, and Mazur–Ulam invariance.
- `PaperLib.Analysis.CStarAlgebra.SinclairHermitian`: Sinclair's theorem on unital $C^*$-algebras and unitary/transpose classification for matrix algebras.
- `PaperLib.Analysis.LipschitzSpace.SumNorm`: Vector-valued Lipschitz spaces `LipschitzSum X E` with the sum norm `‖·‖_∞ + L(·)`, the scalar Hatori–Oi composition theorem, and the Botelho–Jamison–Jiménez-Vargas–Villegas-Vallecillos scalar Hermitian operator theorem.

## Notes on Implicit Assumptions and Prose Remarks

- Tacit non-degeneracy hypotheses omitted in the prose are stated explicitly as typeclasses: `[Nontrivial X]` in `lemma_empty` (so `wx X` is nonempty); `[Nonempty X]` in `prop_3_1`; `[Nonempty X₁] [Nonempty X₂] [Nontrivial A₁] [Nontrivial A₂]` in `lemma_4`, `theorem_isometrydd`, and `theorem_isometrydd_equiv`; and `[Nonempty X₁] [Nonempty X₂] [NeZero n]` in `theorem_matrix_isometry`. Notice `lemma_tako` and `theorem_hermitian` hold unconditionally for all `X` (including empty and subsingleton `X`).
- On `main.tex:882`, the prose sentence reads `$D(1)=1$` for a $*$-derivation `D`, which is an isolated typographical slip immediately written as `D(1) = 0` in the paper's own proofs (`L967`, `L991`, `L1054`); `isStarDerivation_map_one` proves `D 1 = 0`.
- Section 5 (`Concluding comments and remarks`, `L1131–1137`) consists of open research questions and acknowledgments with no formal mathematical claims.
