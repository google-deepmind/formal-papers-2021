# On Column Competent Matrices and Linear Complementarity Problem (`arXiv:2108.06495v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Column Competent Matrices and Linear Complementarity Problem*
- **Author(s)**: A. Dutta, R. Jana, A. K. Das
- **Copyright**: Copyright © 2021 A. Dutta, R. Jana, A. K. Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.06495 (`arXiv:2108.06495v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of A. Dutta, R. Jana, and A. K. Das, *"On Column Competent Matrices and Linear Complementarity Problem"* (`arXiv:2108.06495v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Matrix` and `Complementarity.IsLCPSolution` carriers.

All declarations live inside `namespace Papers.arxiv_2108_06495` and are re-exported by `Papers/arxiv_2108_06495.lean`.

## Module Map

- `Papers/arxiv_2108_06495/Defs.lean`: Core definitions from Sections 1–2 (Hadamard vector product `hadamardVec`, Hadamard map `ψ(z) = z * (A z)` via `hadamardMulVecMap`, column competence `IsColumnCompetent` for Definition 2.1 and `isColumnCompetent_iff_ker_eq` for Definition 2.2, column adequacy `IsColumnAdequate` for Definition 2.3, principal nondegeneracy `IsPrincipallyNondegenerate`, `E₀`-matrices `IsE0Matrix`, LCP feasible/solution/`w`-solution sets, local `z`- and `w`-uniqueness, submatrices, and Schur complements) and complete proofs of Xu's (1999) preliminary results (Lemma 2.1, Theorem 2.1 on finiteness and local uniqueness of `w`-solutions, and Theorem 2.2 on equivalence of column adequacy with column competence plus `P₀`).
- `Papers/arxiv_2108_06495/DegreeTheory.lean`: `R`-matrices (`IsRMatrix`) and Karamardian's equivalence `A ∈ E₀ ∩ R₀ ↔ A ∈ R` (Theorem 2.3), the piecewise-linear LCP map `f_A` (`lcpPiecewiseMap`), complementary cone facets (`complementaryFacetUnion`), local LCP index (`lcpLocalIndex`) and Brouwer degree (`lcpDegree` via `TauCeti.brouwerDegree`), and invariance of local degree under principal pivot transforms (Theorem 2.4).
- `Papers/arxiv_2108_06495/ColumnCompetentProps.lean`: Section 3 matrix-theoretic results (Theorems 3.1–3.10), including Hadamard-kernel characterization (Theorem 3.1), nondegenerate `R₀` property (Theorem 3.2), zero-LCP solutions (Theorems 3.3 and 3.4), diagonal congruence (`IsColumnCompetent.diagonal_conj`) and permutation-similarity invariance (Theorem 3.5), sharp pointwise and universal `Z`-matrix column-competence theorems valid for all `Z`-matrices without any diagonal sign restriction (Theorem 3.6, together with a singular positive-diagonal witness), principal nondegeneracy implies column competence (Theorem 3.7), principal-kernel characterization (Theorem 3.8), principal pivot transform invariance (Theorem 3.9), and column adequacy of `P₀` column competent matrices (Theorem 3.10).
- `Papers/arxiv_2108_06495/Counterexamples.lean`: Genuine non-vacuous counterexamples and hypothesis-consistency witnesses on the unwarped definitions for the literal printed formulations of Theorems 3.3, 3.8, 3.10, 3.11, and 3.12.
- `Papers/arxiv_2108_06495/LCPCharacterization.lean`: Section 3.1 principal pivot transform characterizations (Theorems 3.11 and 3.12) and formal verifications of all nine numerical matrix/LCP examples from Sections 2 and 3.

## Formalization Notes

During formalization of A. Dutta, R. Jana, and A. K. Das, *"On Column Competent Matrices and Linear Complementarity Problem"* (`arXiv:2108.06495v1`, `samplepaper.tex`), the following statement discrepancies were identified and verified by compiling counterexamples on `Matrix (Fin n) (Fin n) ℝ` in `Papers/arxiv_2108_06495/Counterexamples.lean` alongside the amended theorems:

1. **Section 3, Theorem 3.3 (``, `samplepaper.tex:299–304`) — Missing complementarity hypothesis `z_i (A z)_i = 0` (or `≤ 0`)**:
   - *Source statement*: Suppose `A` is column competent with `A ∈ P₀`. Then for `0 ≠ z ≥ 0`, `(z, 0)` is a solution of `LCP(0, A)`.
   - *Note*: Without assuming `z_i (A z)_i = 0` (or `z_i (A z)_i ≤ 0`) for all `i`, `(z, 0)` need not satisfy `0 - A z = 0`. For `A = I₂` (`1 : Matrix (Fin 2) (Fin 2) ℝ`, which is column competent and a `P₀`-matrix) and `z = (1, 2)ᵀ ≥ 0`, `A z = (1, 2)ᵀ ≠ 0`. In the proof (`samplepaper.tex:303`), the authors explicitly invoke `z_i (A z)_i = 0` for all `i`.
   - *Formalization*: `Papers.arxiv_2108_06495.exists_isColumnCompetent_isP0Matrix_not_lcpSolution_zero` (`Counterexamples.lean`) proves the counterexample, and `Papers.arxiv_2108_06495.IsColumnCompetent.isLCPSolution_zero_of_isP0Matrix_of_nonpos_hadamard` (`ColumnCompetentProps.lean`) proves the amended theorem.

2. **Section 3, Theorem 3.8 (``, `samplepaper.tex:383–415`) — Nonnegativity restriction `z ≥ 0` in condition `(b)`**:
   - *Source statement*: Condition `(b)` restricts `0 ≠ z = [z_α; z_β]` to `z ≥ 0` when characterizing column competence via principal kernel vectors `A_{α, α} z_α = 0` with `z_β = 0` and `A z ≠ 0`.
   - *Note*: Non-column-competent matrices whose nonzero Hadamard-kernel vectors all have mixed signs satisfy `(b)` vacuously when restricted to `z ≥ 0`. For `A = [[1, 1, 0], [1, 1, 0], [1, 0, 1]]`, no nonzero `z ≥ 0` with `z_β = 0` satisfies `A_{α, α} z_α = 0`, yet `z = (1, -1, 0)ᵀ` satisfies `z_i (A z)_i = 0` for all `i` with `A z = (0, 0, 1)ᵀ ≠ 0`.
   - *Formalization*: `Papers.arxiv_2108_06495.exists_not_isColumnCompetent_satisfies_nonneg_kernel_condition` (`Counterexamples.lean`) proves the counterexample, and `Papers.arxiv_2108_06495.isColumnCompetent_iff_no_nonzero_principal_kernel_with_mulVec_ne_zero` (`ColumnCompetentProps.lean`) proves the sharp equivalence over all `z ≠ 0`.

3. **Section 3, Theorem 3.10 (`samplepaper.tex:478–486`) — `E₀ ∩ R₀` plus column competence does not imply column adequacy**:
   - *Source statement*: Let `A` be column competent with `A_{α, α}` and `A / A_{α, α}` nonsingular. If `A ∈ E₀ ∩ R₀`, then `A` is column adequate.
   - *Note*: The proof (`samplepaper.tex:485`) assumes that the matrix class `R` is invariant under principal pivot transforms (`A ∈ R ⟹ A' ∈ R`), which does not hold when `det A_{β, β} < 0`. For `A = [[1, 2], [2, 1]]`, `A` is column competent, belongs to `E₀ ∩ R₀`, and has nonsingular `A_{0, 0} = [1]` and `A / A_{0, 0} = [-3]`, yet `z = (1, -1)ᵀ` gives `z_i (A z)_i = -1 ≤ 0` with `A z = (-1, 1)ᵀ ≠ 0`, so `A` is not column adequate. Replacing `A ∈ E₀ ∩ R₀` by `A ∈ P₀` yields the valid characterization (Theorem 2.2).
   - *Formalization*: `Papers.arxiv_2108_06495.exists_isColumnCompetent_isE0Matrix_isR0Matrix_not_isColumnAdequate` (`Counterexamples.lean`) and `Papers.arxiv_2108_06495.IsColumnCompetent.isColumnAdequate_of_isP0Matrix` (`ColumnCompetentProps.lean`).

4. **Section 3.1, Theorem 3.11 (``, `samplepaper.tex:540–577`) — Edge cases `α = ∅` and `w_α ≥ 0` for system `(4)`**:
   - *Source statement*: States that `(w_α, z_β) = (0, 0)` is the only solution of the homogeneous PPT system together with strict inequalities `w_α > 0, z_β > 0`.
   - *Note*: Strict inequalities `w_α > 0, z_β > 0` cannot hold at `(0, 0)` when `α` or `β` is nonempty (so the intended statement is that system `(4)` has no solution when `α` is nonempty, and every solution to the linear equations has `w_α = 0`). When `α = ∅` (e.g., `A = 0, q = 0, z* = 0`), `w_α > 0` holds vacuously while `z_β = (1, 1)ᵀ > 0` solves `(4)`. Furthermore, relaxing `w_α > 0` to `w_α ≥ 0` allows nonzero `z_β > 0` even when `α ≠ ∅` (e.g., `A = [[1, 0], [1, 0]], q = (1, 0)ᵀ, z* = 0, (w_α, z_β) = (0, 1)`).
   - *Formalization*: `Papers.arxiv_2108_06495.IsColumnCompetent.ppt_null_eq_zero_of_isLCPSolution` and `Papers.arxiv_2108_06495.IsColumnCompetent.no_pos_ppt_null_solution` (`LCPCharacterization.lean`), paired with `Papers.arxiv_2108_06495.exists_isColumnCompetent_empty_alpha_pos_ppt_null_solution` and `Papers.arxiv_2108_06495.exists_isColumnCompetent_nonneg_pos_ppt_null_solution` (`Counterexamples.lean`).

5. **Section 3.1, Theorem 3.12 (`samplepaper.tex:578–621`) — Joint inconsistency of hypotheses**:
   - *Source statement*: Assumes `(w_α, z_β)` solves the homogeneous PPT system with `w_α > 0, z_β > 0`, and also assumes `(z_α, z_β) = (0, 0)` is the only solution of `A_{β, α} z_α + A_{β, β} z_β = 0`.
   - *Note*: Whenever `A_{α, α}` is nonsingular, the homogeneous PPT equations imply `A_{β, α} 0 + A_{β, β} z_β = 0`, so the uniqueness assumption forces `z_β = 0` (contradicting `z_β > 0` when `β ≠ ∅`, while `A⁻¹ w_α = 0` forces `w_α = 0` when `β = ∅`). Hence the hypotheses are jointly unsatisfiable on nonempty index sets and the implication holds vacuously.
   - *Formalization*: Both the faithful theorem `Papers.arxiv_2108_06495.isColumnCompetent_of_ppt_null_system_and_unique_zero_kernel` (`LCPCharacterization.lean`) and the inconsistency proof `Papers.arxiv_2108_06495.not_jointly_satisfiable_thm312_hypotheses` (`Counterexamples.lean`) are proved.

6. **Section 3, Example (`samplepaper.tex:371–379`) — `3 × 3` matrix claimed column competent**:
   - *Source statement*: Claims `A = [[3, -2, 0], [-2, 1, 1], [-3, 2, 0]]` is a column competent matrix (`ker ψ = ker A = span {(2, 3, 1)ᵀ}`) yet not column adequate (`z = (0, 0, -1)ᵀ` gives `z_i (A z)_i ≤ 0` with `A z = (0, -1, 0)ᵀ ≠ 0`).
   - *Note*: Taking `z = (0, 0, 1)ᵀ` gives `A z = (0, 1, 0)ᵀ ≠ 0` while `z_i (A z)_i = 0` for all `i = 1, 2, 3`. Thus `z ∈ ker ψ \ ker A`, so `A` is neither column competent nor column adequate.
   - *Formalization*: `Papers.arxiv_2108_06495.example_threeByThree_not_columnCompetent_not_columnAdequate` (`LCPCharacterization.lean`).

7. **Section 3.1, Example (`samplepaper.tex:509–537`) — `3 × 3` matrix claimed column competent with locally unique `w`**:
   - *Source statement*: For `A = [[-2, 1, 3], [4, -2, -6], [1, -1, -1]]` and `q = (1, -2, 1)ᵀ`, claims `A` is column competent (`ker ψ = ker A = span {(2, 1, 1)ᵀ}`) and `w = (0, 0, 0)ᵀ` is a locally unique `w`-solution (whereas `z = (4, 4, 1)ᵀ` is not locally `z`-unique).
   - *Note*: Taking `z = (1, 2, 0)ᵀ` gives `A z = (0, 0, -1)ᵀ ≠ 0` while `z_i (A z)_i = 0` for all `i = 1, 2, 3`, so `A` is not column competent. Moreover, `z_alt(t) = (1 + t, 1 + 2 t, 0)ᵀ` (`t ∈ [0, 1]`) solves `LCP(q, A)` with `w_alt(t) = (0, 0, 1 - t)ᵀ`, showing that `w = (0, 0, 0)ᵀ` is not locally `w`-unique either.
   - *Formalization*: `Papers.arxiv_2108_06495.example_nonLocallyUniqueZ_threeByThree` (`LCPCharacterization.lean`).
