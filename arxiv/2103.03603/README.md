# Generalized Euclidean Distance Matrices (`arXiv:2103.03603v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of R. Balaji, R. B. Bapat, and Shivani Goel, *Generalized Euclidean distance matrices* (`arXiv:2103.03603v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`Generalised_euclidean_distance_matrices.tex`, version `arXiv:2103.03603v2`) of R. Balaji, R. B. Bapat, and Shivani Goel, *Generalized Euclidean distance matrices*, together with Lean 4 counterexamples and sharp amended statements.

### 1. Symmetry characterization of generalized Euclidean distance matrices

- **Source location (`arXiv:2103.03603v2`)**: Abstract (line 107), Section 1.1 (line 156), and Section 1.2 remark following Definition 1.3 (lines 213–214).
- **Note**: The text states that a generalized Euclidean distance matrix $D = [d_{ij}]$ with $d_{ij} = a^2 l_{ii} + b^2 l_{jj} - 2ab l_{ij}$ ($a, b > 0$, $L$ a generalized Laplacian) is symmetric if and only if $a = b$, and that a GEDM is not symmetric unless it is an EDM. Because
  $$d_{ij} - d_{ji} = (a^2 - b^2)(l_{ii} - l_{jj}),$$
  entrywise symmetry holds if and only if $a = b$ **or** $L$ has constant diagonal ($l_{ii} = l_{jj}$ for all $i, j$). Whenever $L \neq 0$ has constant diagonal (for instance, the Laplacian of any regular graph) and $a \neq b > 0$, $D$ is symmetric yet has nonzero diagonal $\mathrm{diag}(D) = (a - b)^2 \mathrm{diag}(L) \neq 0$, so $D$ is not an EDM.
- **Lean counterexample and repair (`Papers/arxiv_2103_03603/Defs.lean`)**:
  - Counterexample: `k3SymmetricGEDM` (`gedm 1 2 k3Laplacian` for the $3 \times 3$ complete-graph Laplacian `k3Laplacian`), verified symmetric and not an EDM in `isGEDM_and_isSymm_and_not_isEDM_k3SymmetricGEDM`.
  - Repaired characterizations: `isSymm_gedm_iff` and `IsGEDM.isEDM_iff_diag_eq_zero`.

### 2. Null space inclusion in Theorem 2.5

- **Source location (`arXiv:2103.03603v2`)**: Section 2.3, Theorem 2.5 (line 565).
- **Note**: Theorem 2.5 is stated as "If $D$ is a GEDM, then $\mathbf{1} \in \mathrm{null}(D)$." As indicated in the sentence immediately preceding Theorem 2.5 (line 562) and proved on lines 567–619, the actual conclusion is $\mathrm{null}(D) \subseteq \mathbf{1}^\perp$ (for $D \neq 0$). Indeed, for every nonzero GEDM $D$,
  $$\mathbf{1}' D \mathbf{1} = (a^2 + b^2) n\,\mathrm{trace}(L) > 0,$$
  so $\mathbf{1} \notin \mathrm{null}(D)$.
- **Lean counterexample and repair (`Papers/arxiv_2103_03603/NullSpace.lean`)**:
  - Counterexample: `exampleGEDM` from Example 1.4 satisfies $D \mathbf{1} = (99, 99, 102)' \neq 0$, proved in `onesVec_notMem_ker_exampleGEDM`.
  - Amended statements: `IsGEDM.ker_mulVecLin_le_onesOrthogonal` and `IsGEDM.onesVec_notMem_ker`.

### 3. Transpose null space inclusion in Corollary 2.6

- **Source location (`arXiv:2103.03603v2`)**: Section 2.3, Corollary 2.6 (line 622).
- **Note**: Corollary 2.6 is stated as "$\mathbf{1} \in \mathrm{null}(D')$." Because $D'$ is itself a nonzero GEDM, $\mathbf{1} \notin \mathrm{null}(D')$ and the correct conclusion is $\mathrm{null}(D') \subseteq \mathbf{1}^\perp$.
- **Lean counterexample and repair (`Papers/arxiv_2103_03603/NullSpace.lean`)**:
  - Counterexample: `exampleGEDMᵀ` satisfies $D' \mathbf{1} = (91, 91, 118)' \neq 0$, proved in `onesVec_notMem_ker_transpose_exampleGEDM`.
  - Amended statements: `IsGEDM.ker_transpose_mulVecLin_le_onesOrthogonal` and `IsGEDM.onesVec_notMem_ker_transpose`.

### 4. Omitted scalar factor $1/n$ in the proof of Theorem 2.12

- **Source location (`arXiv:2103.03603v2`)**: Section 2.4, proof of Theorem 2.12 (line 759).
- **Note**: In the proofs of Theorems 2.12 and 2.13, the conjugation identity $(W^{-1} U' D U W)^\dagger = W^{-1} U' D^\dagger U W$ holds identically for all $a, b > 0$: because $\mathbf{1} \in \mathrm{col}(D) \cap \mathrm{col}(D')$ (Corollary 2.7), both orthogonal projectors $U'(D D^\dagger)U$ and $U'(D^\dagger D)U$ fix $e_1$ and therefore commute with $W = \mathrm{Diag}(b/a, 1, \dotsc, 1)$. In the final step of Theorem 2.12's proof, $e_1' W^{-1} U' = (a/b) n^{-1/2} \mathbf{1}'$ and $U W e_1 = (b/a) n^{-1/2} \mathbf{1}$, so the $(a/b)$ and $(b/a)$ factors cancel and $-e_1' W^{-1} U' D^\dagger U W e_1 = -\frac{1}{n} \mathbf{1}' D^\dagger \mathbf{1}$; the proof omits only the positive scalar factor $1/n$, which does not affect the conclusion $\mathbf{1}' D^\dagger \mathbf{1} \ge 0$. In Lean, both Theorem 2.12 ($\mathbf{1}' D^\dagger \mathbf{1} \ge 0$) and Theorem 2.13 ($-P D^\dagger P \ge 0$) are proved directly from the closed-form pseudoinverses in `Papers/arxiv_2103_03603/PinvFormula.lean`.
- **Lean verification (`Papers/arxiv_2103_03603/MoorePenrose.lean`)**: `IsGEDM.onesVec_dotProduct_pinv_onesVec_nonneg` and `IsGEDM.posSemidef_neg_centeringProj_mul_pinv_mul_centeringProj`.

### 5. Distinct-parameter hypothesis $a \neq b$ in Theorem 3.1

- **Source location (`arXiv:2103.03603v2`)**: Section 3.1, Theorem 3.1 (lines 1094–1099).
- **Note**: Theorem 3.1 assumes $a, b > 0$ and $\mathrm{rank}(S) = n - 1$ for an $n \times n$ generalized Laplacian $S$, and concludes that $f_{ij} = \max(d_{ij}, d_{ji}) > 0$ for all $i, j$ and $[1/f_{ij}]$ is infinitely divisible. Definition 1.3 explicitly allows $a = b > 0$ (classical EDMs), in which case every diagonal entry satisfies $d_{ii} = (a - b)^2 s_{ii} = 0$, so $f_{ii} = 0$ and $1/f_{ii}$ is undefined. Adding $a \neq b$ (and $n \ge 2$) ensures $f_{ii} = (a - b)^2 s_{ii} > 0$, because $\mathrm{rank}(S) = n - 1$ forces $s_{ii} > 0$ for every $i$.
- **Lean counterexample and repair (`Papers/arxiv_2103_03603/InfinitelyDivisible.lean`)**:
  - Counterexamples: `not_forall_pos_gedmMaxMatrix_exampleLaplacian_eq_params` and `not_isInfinitelyDivisible_inv_gedmMaxMatrix_exampleLaplacian_eq_params`, showing that for $S = \text{exampleLaplacian}$ ($n = 3$, $\mathrm{rank}(S) = 2 = n - 1$) and $a = b = 1$, $f_{00} = 0$ and $[1/f_{ij}]$ is not infinitely divisible.
  - Amended theorem: `pos_and_isInfinitelyDivisible_inv_gedmMaxMatrix` (with `2 ≤ n` and `a ≠ b`).

## Source & Attribution

- **Title**: *Generalized Euclidean distance matrices*
- **Author(s)**: R. Balaji, R. B. Bapat, Shivani Goel
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2103.03603 (`arXiv:2103.03603`, version `arXiv:2103.03603v2`); arXiv math.FA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of Sections 1, 2 (2.1–2.6), and 3 (3.1) of `arXiv:2103.03603v2`, including all definitions, lemmas, propositions, theorems, corollaries, and numerical examples, together with adjusted formulations and counterexamples for minor statement/proof slips documented in `## Formalization Notes`.

## Paper-to-Module Mapping

| Paper Section (`arXiv:2103.03603v2`) | Paper Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1, 1.1–1.3 | Theorem 1.1 (Menger–Schoenberg), Definitions 1.2–1.3 (`IsGenLaplacian`, `IsGEDM`), Example 1.4, Proposition 1.5, Preliminaries (N1)–(N8) | `Papers/arxiv_2103_03603/Defs.lean` | `IsEDM`, `IsGenLaplacian`, `menger_schoenberg_edm_tfae`, `gedm`, `IsGEDM`, `isGEDM_iff_exists_innerProductSpace`, `ferland_nonpos_on_orthogonal_of_bordered`, `exampleLaplacian`, `exampleGEDM`, `k3SymmetricGEDM` |
| Section 2.1 | Theorem 2.1, Corollary 2.2 | `Papers/arxiv_2103_03603/Spectrum.lean` | `IsGEDM.exists_isSymm_conj`, `IsGEDM.hasRealSpectrum`, `IsGEDM.posEigenvalueCount_eq_one`, `IsGEDM.hasRealSpectrum_borderedMatrix`, `IsGEDM.posEigenvalueCount_borderedMatrix_eq_one` |
| Section 2.2 | Corollary 2.3, Example 2.4 | `Papers/arxiv_2103_03603/Spectrum.lean` | `shiftedRpow`, `IsGEDM.isMMatrix_shiftedRpow`, `example24GEDM` |
| Section 2.3 | Theorem 2.5, Corollaries 2.6–2.10 | `Papers/arxiv_2103_03603/NullSpace.lean` | `IsGEDM.ker_mulVecLin_le_onesOrthogonal`, `IsGEDM.ker_transpose_mulVecLin_le_onesOrthogonal`, `IsGEDM.onesVec_mem_range`, `IsGEDM.onesVec_mem_range_transpose`, `IsGEDM.onesVec_dotProduct_pinv_onesVec_eq_zero_iff`, `ker_gedm_eq_ker_gedm_one_one`, `rank_gedm_eq_rank_gedm_one_one` |
| Sections 2.4–2.5 (structural formulas) | Closed-form $(a^2 \widetilde{L} J + b^2 J \widetilde{L} - 2ab L)^\dagger$ and $D D^\dagger$ in both regimes | `Papers/arxiv_2103_03603/PinvFormula.lean` | `gedmDiagResidual`, `pinv_gedm_eq_of_gedmDiagResidual_eq_zero`, `mul_pinv_gedm_of_gedmDiagResidual_eq_zero`, `pinv_gedm_eq_of_gedmDiagResidual_ne_zero`, `mul_pinv_gedm_of_gedmDiagResidual_ne_zero` |
| Section 2.4 | Theorems 2.11, 2.12, 2.13, Corollary 2.14, Theorem 2.15 | `Papers/arxiv_2103_03603/MoorePenrose.lean` | `IsGEDM.onesVec_dotProduct_gInv_onesVec_eq`, `IsGEDM.onesVec_dotProduct_pinv_onesVec_nonneg`, `IsGEDM.posSemidef_neg_centeringProj_mul_pinv_mul_centeringProj`, `IsGEDM.dotProduct_pinv_mulVec_nonpos_of_mem_onesOrthogonal`, `IsGEDM.zero_lt_onesVec_dotProduct_pinv_onesVec_iff` |
| Section 2.5 | Tarazaga–Hayden–Wells characterization, Definition 2.16, Theorem 2.17, Corollary 2.18, Theorem 2.19 | `Papers/arxiv_2103_03603/CircumGEDM.lean` | `IsCircumEDM`, `isCircumEDM_iff_exists_eq_mulVec`, `isCircumEDM_iff_onesVec_dotProduct_pinv_pos`, `IsCircumGEDM`, `IsGEDM.isCircumGEDM_iff_onesVec_dotProduct_pinv_pos`, `IsCircumGEDM.rank_eq_rank_add_one`, `rank_gedm_eq_rank_add_one_or_add_two`, `IsCircumGEDM.pinv_eq_neg_inv_smul_pinv_add` |
| Section 2.6 | Theorems 2.20, 2.21, Corollary 2.22 | `Papers/arxiv_2103_03603/Majorization.lean` | `IsGEDM.diag_majorizedBy_sortedEigenvalues`, `IsGEDM.sortedEigenvalues_majorizedBy_symmPart`, `IsGEDM.perronRoot_le_perronRoot_symmPart`, `IsGEDM.spectralRadius_le_spectralRadius_symmPart` |
| Section 3, 3.1 | Infinitely divisible matrices, Theorem 3.1 | `Papers/arxiv_2103_03603/InfinitelyDivisible.lean` | `IsInfinitelyDivisible`, `isInfinitelyDivisible_inv_of_isSymm_of_pos_of_posEigenvalueCount_le_one`, `gedmMaxMatrix`, `pos_and_isInfinitelyDivisible_inv_gedmMaxMatrix`, `pos_and_isInfinitelyDivisible_inv_gedmMaxMatrix_exampleLaplacian` |
| Umbrella export | All modules above | `Papers/arxiv_2103_03603.lean` | Exports all eight paper modules |
