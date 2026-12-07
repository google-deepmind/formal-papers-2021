# An Analogue of the Relationship Between SVD and Pseudoinverse Over Double-Complex Matrices

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ran Gutin**, *"An analogue of the relationship between SVD and pseudoinverse over double-complex matrices"*, `arXiv:2105.10455v2` (`math.RA`, 2021).

## Source & Attribution

- **Title**: *An analogue of the relationship between SVD and pseudoinverse over double-complex matrices*
- **Author(s)**: Ran Gutin
- **Copyright**: Copyright © 2021 Ran Gutin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.10455 (`arXiv:2105.10455v2`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and counterexamples in the compiled paper are formalized in `namespace Papers.arxiv_2105_10455` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`SplitComplex ℝ`, `SplitComplex ℂ`, `Matrix.IsMoorePenroseInverse`, `Matrix.upperJordanBlock`, `Matrix.sigmaBlockDiag`, `Matrix.jordanNormalMatrix`) and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2105_10455/Basic.lean` | Sections 2, 3, 4 | `DoubleNumber` (`SplitComplex ℝ`), `DoubleComplex` (`SplitComplex ℂ`), idempotent basis $e = \frac{1+j}{2}$ and $e^* = \frac{1-j}{2}$, matrix pairing $[A, B] = A \frac{1+j}{2} + B^T \frac{1-j}{2}$ (`doubleMatrix`, `fstMat`, `sndMat`), componentwise addition, twisted multiplication $[A, B][C, D] = [AC, DB]$, conjugate-transposition $[A, B]^* = [B, A]$, Hermitian (`M.IsHermitian ↔ A = B`), unitary (`IsDoubleUnitary M ↔ M = [A, A⁻¹]`), triangular, diagonal, and complex (`M = [A, A^T]`) matrix families, the role of involutions (`doubleMatrixConj`, `starConjTranspose`), and naive double-complex SVD (`IsNaiveDoubleSVD`). |
| `Papers/arxiv_2105_10455/JordanSVD.lean` | Sections 5, 8 | Complex Jordan matrices (`IsComplexJordanMatrix`), Definition 5.1 (`IsJordanSVD`, `HasJordanSVD`), Section 8 pair characterization ($A = P J Q^{-1}$, $B = Q J P^{-1}$), existence of Jordan SVD for non-singular matrices, the three necessary conditions ($\mathrm{rank}(A) = \mathrm{rank}(B)$, $\sqrt{AB}$ exists, $\sqrt{BA}$ exists) and the $2 \times 2$ counterexample, Definition 5.2 (polar decomposition `IsDoublePolarDecomposition`), Theorem 5.1 (`hasJordanSVD_iff_hasDoublePolarDecomposition`), Algebraic Polar Decomposition connection, and Definition 5.3 (double-number Jordan SVD `IsDoubleNumberJordanSVD`). |
| `Papers/arxiv_2105_10455/Pseudoinverse.lean` | Section 6 | Double-complex Moore–Penrose pseudoinverse (`Matrix.IsMoorePenroseInverse`, `HasDoublePseudoinverse`), uniqueness, $1 \times 1$ non-existence witness $M = \frac{1+j}{2}$, componentwise expansion of the four Moore–Penrose axioms (`isMoorePenroseInverse_doubleMatrix_iff`), Lemma 6.1 (necessary range/isomorphism condition), the four subspace-splitting diagrams (`MatchesForwardDiagram`, `MatchesReverseDiagram`, `MatchesFourDiagrams`), Theorem 6.1 (pseudoinverse implies diagrams), Theorem 6.2 (diagrams imply pseudoinverse), Theorem 6.3 (necessary and sufficient range condition), and Corollary 6.3.1 (necessary and sufficient rank condition). |
| `Papers/arxiv_2105_10455/OrthonormalExtension.lean` | Section 7 | $2 \times 2$ nilpotent Jordan block example having a Jordan SVD but no pseudoinverse, Lemma 7.1 (existence of $\sqrt{AB}$ whose Jordan Normal Form has no non-trivially nilpotent Jordan blocks), and Lemma 7.2 (zero-norm witness $(1, j)^T$, Gram–Schmidt rank witness, extension of orthonormal sets of double-complex vectors to linearly independent spanning orthonormal bases, and completion of partial unitary matrices). |
| `Papers/arxiv_2105_10455/JordanSVDPseudoinverse.lean` | Sections 7, 8 | Lemma 7.3 (pseudoinverse of direct sums of matrices over arbitrary rings with involution and $(L \oplus M)^+ = L^+ \oplus M^+$), Lemma 7.4 (complex and double-complex pseudoinverses of direct sums of Jordan blocks), Lemma 7.5 ($\ker(M^* M) = \ker(M)$), Theorem 7.1 (existence of pseudoinverse implies existence of Jordan SVD with $J^+$ the complex Moore–Penrose pseudoinverse of $J$ and $M^+ = V [J^+, J^+] U^*$), and the Section 8 sufficient rank condition. |
