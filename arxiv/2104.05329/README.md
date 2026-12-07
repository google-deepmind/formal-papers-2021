# ST-SVD Factorization and s-Diagonal Tensors (`arXiv:2104.05329v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"ST-SVD Factorization and s-Diagonal Tensors"* by Chen Ling, Jinjie Liu,
Chen Ouyang, and Liqun Qi (`arXiv:2104.05329v3`).

> **Note on Theorem 4.3 (`LLOQnew.tex:303-312`, `arXiv:2104.05329v3`):** The third
> sentence of Theorem 4.3—which asserts without restriction on $m, n \ge 1$
> ($p \ge 2$) that any two nonzero orthogonal equivalence classes in $T(m, n, p)$ admit a
> bijection—is negated when $m = n = 1$
> (`Papers.arxiv_2104_05329.not_forall_nonempty_equiv_orthEquivClass`,
> `Papers.arxiv_2104_05329.orthEquivClass_counterexample_112`,
> `Papers.arxiv_2104_05329.not_nonempty_equiv_orthEquivClass_one_one`). We prove both the literal
> negation under all standing assumptions and the sharp repaired equicardinality theorem under
> `2 ≤ m ∨ 2 ≤ n` (`Papers.arxiv_2104_05329.nonempty_equiv_orthEquivClass_of_ne_zero`,
> `Papers.arxiv_2104_05329.forall_nonempty_equiv_orthEquivClass_iff`). See
> [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *ST-SVD Factorization and s-Diagonal Tensors*
- **Author(s)**: Chen Ling, Jinjie Liu, Chen Ouyang, Liqun Qi
- **Copyright**: Copyright © 2021 Chen Ling, Jinjie Liu, Chen Ouyang, Liqun Qi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.05329 (`arXiv:2104.05329v3`, `arXiv:2104.05329`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Theorem 4.3 (`LLOQnew.tex:303-312`, `arXiv:2104.05329v3`), third sentence (equicardinality of nonzero orthogonal equivalence classes)**:
   - Under `CMSLATEX.CLS` without `onethmnum`, Section 4 uses independent counters for `definition`, `theorem`, and `proposition`, so the three theorems in Section 4 compile as Theorems 4.1, 4.2, and 4.3 and the two propositions compile as Propositions 4.1 and 4.2. Under the paper's standing assumptions (`LLOQnew.tex:155`: $m, n \ge 1$ and $p \ge 2$), the third sentence of Theorem 4.3 asserts that any two nonzero orthogonal equivalence classes in $T(m, n, p)$ have the same cardinality. In the proof (`LLOQnew.tex:307-311`), elements of the classes of two nonzero s-diagonal tensors $\mathcal{S}_1, \mathcal{S}_2$ are paired via $\mathcal{U} * \mathcal{S}_1 * \mathcal{V}^\top \leftrightarrow \mathcal{U} * \mathcal{S}_2 * \mathcal{V}^\top$ for $\mathcal{U} \in O(m, m, p)$ and $\mathcal{V} \in O(n, n, p)$, without accounting for the two-sided orthogonal stabilizers of $\mathcal{S}_1$ and $\mathcal{S}_2$.
   - When $m = n = 1$ and $p \ge 2$, the constant nonzero s-diagonal tensor $\mathcal{S}_2 \in S(1, 1, p)$ with every entry equal to $1/p$ (`Papers.arxiv_2104_05329.constSDiagonal11 p`) has mode-3 DFT slices $\Delta^{(1)}(\mathcal{S}_2) = [1]$ and $\Delta^{(k)}(\mathcal{S}_2) = [0]$ for $2 \le k \le p$. Since $\Delta^{(1)}(\mathcal{U}), \Delta^{(1)}(\mathcal{V}) \in \{\pm 1\}$ for all $\mathcal{U}, \mathcal{V} \in O(1, 1, p)$, its orthogonal equivalence class is $\{\mathcal{S}_2, -\mathcal{S}_2\}$ of cardinality $2$ (`Papers.arxiv_2104_05329.orthEquivClass_constSDiagonal11_eq_pair`). By contrast, the class of $\mathcal{S}_1 = \mathcal{I}_{11p}$ (`Papers.arxiv_2104_05329.identityTensor 1 p`) contains at least the four distinct signed mode-3 shift tensors $\pm \mathcal{I}_{11p}$ and $\pm \mathcal{E}_2$ (cardinality $4$ for $p = 2$, continuum for $p \ge 3$). Thus no bijection exists between these classes, as formalized in `Papers/arxiv_2104_05329/OrthogonalPartition.lean` (`Papers.arxiv_2104_05329.not_forall_nonempty_equiv_orthEquivClass`, backed by `Papers.arxiv_2104_05329.orthEquivClass_counterexample_112` on `Tensor3 1 1 2` and `Papers.arxiv_2104_05329.not_nonempty_equiv_orthEquivClass_one_one` on `Tensor3 1 1 p` for all `2 ≤ p`, together with standing-hypothesis non-vacuity `Papers.arxiv_2104_05329.standing_hypotheses_nonvacuous`).
   - Whenever $\max(m, n) \ge 2$ (`2 ≤ m ∨ 2 ≤ n`), planar Cayley rotations in $O(m, m, p)$ or $O(n, n, p)$ embed $\mathbb{R}$ into every nonzero orthogonal equivalence class, so by Cantor–Bernstein every nonzero class has continuum cardinality and any two nonzero classes are in bijection (`Papers.arxiv_2104_05329.nonempty_equiv_orthEquivClass_of_ne_zero`), yielding the exact equivalence `2 ≤ m ∨ 2 ≤ n` (`Papers.arxiv_2104_05329.forall_nonempty_equiv_orthEquivClass_iff`). No downstream results depend on this third sentence; all remaining clauses of Theorem 4.3 and all results in Sections 5–8 hold unconditionally for all $m, n \ge 1$ and $p \ge 2$ and are formalized in full.
2. **Minor typographical slips in `LLOQnew.tex`**:
   - At `LLOQnew.tex:254-255`, the Kronecker factors on the right of $\Phi(\mathcal{A})$ and on the left of $\Psi(\mathcal{A})$ have transposed dimensions $I_n, I_m$; the well-typed expressions for $\mathcal{U} \in T(m, m, p)$ and $\mathcal{V} \in T(n, n, p)$ use $I_m$ and $I_n$, respectively, as formalized in `Papers.arxiv_2104_05329.exists_isOrthogonalTensor_tProd_kilmerMartin`.
   - At `LLOQnew.tex:540` (inside Subsection 7.2 for $p = 3$), *"For $p = 2$, this condition is stronger than the tubal leading entry maximum property (5.3)"* refers to $p = 3$ under third-mode symmetry (7.3), formalized in `Papers.arxiv_2104_05329.hasTubalLeadingMax_of_p3`.

## Mathematical Scope

All sound definitions, propositions, theorems, and counterexamples in Sections 2–7 (together with
the fiber-partition remark in Section 8) of `arXiv:2104.05329v3` are formalized in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2104_05329` on canonical `PaperLib` carriers (`Matrix.TProduct.*`,
`Matrix.blockCirculant`, `Matrix.blockDiagRect`, `Matrix.posDFTMatrix`, `Matrix.rectDiagMatrix`),
with no external axiomatic pillars or open-conjecture hypotheses:

1. **Third-order real tensor algebra and T-product (Section 2)**: the real vector space
   $T(m, n, p)$ (`Tensor3 m n p`), frontal slices, the f-diagonal subspace $F(m, n, p)$
   (`IsFDiagonal`, `fDiagonalSubmodule`), block-circulant matricization `bcirc` and inverse
   `invBcirc`, block symmetry (`IsBlockSymmetric`), tensor transpose `tTranspose`, identity tensor
   `identityTensor`, `unfold`/`fold`, associative T-product `tProd`, and the orthogonal tensor group
   $O(m, m, p)$ (`IsOrthogonalTensor`, `OrthogonalTensorGroup`).
2. **Kilmer–Martin mapping, T-singular values, and ST-SVD (Sections 3–4)**: Discrete Fourier
   Transform block-diagonalization $\Delta(\mathcal{A})$ (`dftSlice`, `dftBlockDiag`), singular-value
   slices $D(\mathcal{A})$ (`svdDiagEntry`, `svdDiagSlice`), the Kilmer–Martin mapping
   $\mathcal{S} = G(\mathcal{A})$ (`kilmerMartin`) and its inverse-DFT formula, existence of
   orthogonal T-SVD factors via conjugate-symmetric Fourier SVDs
   (`exists_isOrthogonalTensor_tProd_kilmerMartin`), T-singular values $\sigma_i(\mathcal{A})$
   (`tSingularValue`), tensor tubal rank (`tubalRank`), s-diagonal tensors $S(m, n, p)$
   (`IsSDiagonal`, `sDiagonalSet`), ST-SVD factorizations (`IsSTSVD`, `HasSTSVD`), orthogonal
   invariance $G(\mathcal{A}) = G(\mathcal{B})$ (`kilmerMartin_eq_of_isOrthEquiv`), the fixed-point
   criterion $\mathcal{S} \in S(m, n, p) \iff G(\mathcal{S}) = \mathcal{S}$
   (`isSDiagonal_iff_kilmerMartin_eq_self`), the partial squared-tube bound
   $\sum_{l=1}^s \sum_{k=1}^p \mathcal{A}(i_l, j_l, k)^2 \le \sum_{l=1}^s \sigma_l(\mathcal{A})^2$
   (`sum_pair_sq_le_sum_tSingularValue_sq`), and ST-SVD uniqueness of the s-diagonal factor
   (`kilmerMartin_eq_and_isSTSVD_of_tProd`).
3. **Orthogonal partition of $T(m, n, p)$ (Section 4, Theorem 4.3)**: equivalence
   classes `orthEquivClass` coinciding with fibers $G^{-1}(\mathcal{S})$, existence and uniqueness
   of the s-diagonal representative per class (`existsUnique_isSDiagonal_mem_orthEquivClass`),
   canonical quotient bijection `orthQuotientEquivSDiagonal`, invariance and closed-form entry
   formulas for tensor tubal rank and T-singular values, literal disproof of the unrestricted
   $m = n = 1$ equicardinality assertion (`not_forall_nonempty_equiv_orthEquivClass`), and the exact
   dimension criterion $2 \le m \lor 2 \le n$ for equicardinality of nonzero orthogonal equivalence
   classes (`nonempty_equiv_orthEquivClass_of_ne_zero`, `forall_nonempty_equiv_orthEquivClass_iff`;
   see [Formalization Notes](#formalization-notes) for the $m = n = 1$ boundary analysis).
4. **Necessary conditions and $3 \times 3 \times 3$ insufficiency witness (Section 5)**: tubal
   2-norm decay (`HasTubalTwoNormDecay`), first frontal slice decay (`HasFirstSliceDecay`), third
   mode symmetry (`HasThirdModeSymmetry` and equivalence with block symmetry of `bcirc`), tubal
   leading entry maximum (`HasTubalLeadingMax`), proof that every $\mathcal{S} \in S(m, n, p)$
   satisfies all four conditions (`necessary_conditions_of_isSDiagonal`), and the explicit
   $3 \times 3 \times 3$ f-diagonal counterexample (`insufficiencyWitness333`,
   `insufficiency_of_four_necessary_conditions`).
5. **General Fourier characterization and closed convex cone (Section 6)**: reality and rectangular
   diagonality of $\Delta(\mathcal{S})$ under third mode symmetry (`dftBlockDiag_real_and_diag`),
   necessary and sufficient Fourier nonnegativity and decay inequalities
   (`isSDiagonal_iff_dft_nonneg_and_diff_nonneg`), and the closed pointed salient convex-cone
   structure of $S(m, n, p)$ (`sDiagonalCone`, `convex_sDiagonalSet`, `isClosed_sDiagonalSet`,
   `salient_sDiagonalCone`).
6. **Direct algebraic characterizations for $p = 2, 3, 4$ (Section 7)**: root-free entrywise
   necessary and sufficient conditions for $S(m, n, 2)$ (`isSDiagonal_p2_iff`), $S(m, n, 3)$
   (`isSDiagonal_p3_iff`), and $S(m, n, 4)$ (`isSDiagonal_p4_iff`), together with rectangular
   negative-entry witnesses and non-f-diagonal ST-SVD examples (`sDiagonalNegWitness232`,
   `sDiagonalNegWitness233`, `sDiagonalNegWitness234`, `joint_nonvacuity_p4_rectangular`).

## Section-to-Module Mapping

| Paper Section (`LLOQnew.tex`) | Lean Module | Main Contents |
| :--- | :--- | :--- |
| Umbrella | `Papers/arxiv_2104_05329.lean` | Re-exports all modules for `arXiv:2104.05329v3` |
| Section 2 (Preliminaries) | `Papers/arxiv_2104_05329/Preliminaries.lean` | `Tensor3`, `IsFDiagonal`, `fDiagonalSubmodule`, `bcirc`, `invBcirc`, `IsBlockSymmetric`, `tTranspose`, `identityTensor`, `unfold`, `fold`, `tProd`, `IsOrthogonalTensor`, `OrthogonalTensorGroup` |
| Sections 3, 4, 7 (DFT & SVD matrix foundations) | `Papers/arxiv_2104_05329/DFTMatrix.lean` | `omegaRoot`, `dftMatrix`, `invDftMatrix`, Kronecker DFT block-diagonalization and synthesis, 1D Parseval laws, `exists_conjSymm_unitary_full_svd`, `sum_norm_sq_apply_le_sum_singularValues_sq` |
| Section 3 & Section 4 (Def. 4.1, Thms 4.1–4.2, Props 4.1–4.2) | `Papers/arxiv_2104_05329/KilmerMartin.lean` | `dftSlice`, `dftBlockDiag`, `svdDiagEntry`, `kilmerMartin`, `tSingularValue`, `tubalRank`, `IsSDiagonal`, `IsOrthEquiv`, `IsSTSVD`, `kilmerMartin_eq_of_isOrthEquiv`, `isSDiagonal_iff_kilmerMartin_eq_self`, `sum_pair_sq_le_sum_tSingularValue_sq`, `kilmerMartin_eq_and_isSTSVD_of_tProd` |
| Section 4 (Theorem 4.3) & Section 8 (fiber remark) | `Papers/arxiv_2104_05329/OrthogonalPartition.lean` | `orthEquivSetoid`, `orthEquivClass`, `existsUnique_isSDiagonal_mem_orthEquivClass`, `orthQuotientEquivSDiagonal`, `nonempty_equiv_orthEquivClass_of_ne_zero`, `orthEquivClass_counterexample_112`, `forall_nonempty_equiv_orthEquivClass_iff` |
| Section 5 (Necessary conditions, Thm 5.1, $3 \times 3 \times 3$ example) | `Papers/arxiv_2104_05329/NecessaryConditions.lean` | `HasTubalTwoNormDecay`, `HasFirstSliceDecay`, `HasThirdModeSymmetry`, `HasTubalLeadingMax`, `necessary_conditions_of_isSDiagonal`, `insufficiencyWitness333`, `insufficiency_of_four_necessary_conditions` |
| Section 6 (Theorem 6.1 & closed convex cone) | `Papers/arxiv_2104_05329/GeneralCharacterization.lean` | `dftDiagEntry`, `nextDiagTube`, `dftBlockDiag_real_and_diag`, `isSDiagonal_iff_dft_nonneg_and_diff_nonneg`, `sDiagonalCone`, `convex_sDiagonalSet`, `isClosed_sDiagonalSet` |
| Section 7 (Cases $p = 2, 3, 4$) | `Papers/arxiv_2104_05329/LowModeCases.lean` | `isSDiagonal_p2_iff`, `isSDiagonal_p3_iff`, `isSDiagonal_p4_iff`, `sDiagonalNegWitness232`, `sDiagonalNegWitness233`, `sDiagonalNegWitness234`, `joint_nonvacuity_p4_rectangular` |
