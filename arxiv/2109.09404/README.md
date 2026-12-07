# Low-rank decomposition for quantum simulations with complex basis functions (`arXiv:2109.09404v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael P. Kaicher, *"Low-rank decomposition for quantum simulations with complex basis functions"* ([`arXiv:2109.09404v1`](https://arxiv.org/abs/2109.09404)).

## Formalization Notes

Source paper: Michael P. Kaicher, *"Low-rank decomposition for quantum simulations with complex basis functions"*, [`arXiv:2109.09404v1`](https://arxiv.org/abs/2109.09404) (`kaicher_JMP_submission_1.tex`).

Three local statement discrepancies appear in the compiled LaTeX source. In each case, the paper's overall decomposition strategy and conclusion remain sound once the local statement is sharpened; all three discrepancies are verified by explicit counterexamples on canonical carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2109_09404/ErrataCounterexamples.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), paired with sharp amended theorems proving all downstream results.

### 1. Non-negativity of eigenvalues in Eq. `\eqref{p1079}` (`kaicher_JMP_submission_1.tex:163–166`)

- **Source statement**: After flattening the real eight-fold symmetric tensor $h_{p,q,r,s}$ to the real symmetric matrix $h_{ps,qr}$ and diagonalizing $h = O^{[h]} \Sigma^{[h]} (O^{[h]})^T$, the text writes that *$\Sigma^{[h]}$ is a $(N_f^2 \times N_f^2)$-diagonal matrix with non-negative real-valued entries*.
- **Note**: Eight-fold symmetry (`\eqref{p1078}`, `kaicher_JMP_submission_1.tex:151–153`) forces $h_{p,p,s,s} = 0$, so every diagonal entry of the flattened matrix $h_{ps,qr}$ vanishes and $\mathrm{Tr}(h_{ps,qr}) = 0$. Consequently, any nonzero eight-fold symmetric tensor has eigenvalues summing to $0$ and therefore necessarily possesses strictly negative eigenvalues.
- **Counterexamples (`Papers.arxiv_2109_09404`)**:
  - `not_exists_nonneg_orthogonal_diag_of_ne_zero`: proves for every `N : ℕ` and every nonzero eight-fold symmetric tensor `h` that no orthogonal diagonalization has everywhere non-negative diagonal entries.
  - `sampleTensorTwo_neg_eigenvalue`: exhibits an explicit $-1$ eigenvector for the two-orbital nonzero eight-fold symmetric tensor `sampleTensorTwo`.
- **Formalization**: Non-negativity of $\Sigma^{[h]}$ is not used in Eqs. `\eqref{p1080}`–`\eqref{nm10}` or `\eqref{mn5}`; `exists_orthogonal_diag_of_isSymm` and `flattenTensor_orthogonal_diag` in [`SpectralDecomposition.lean`](Papers/arxiv_2109_09404/SpectralDecomposition.lean) state `σ : _ → ℝ` without a sign restriction.

### 2. Disjointness $L_{\mathcal S} \cap L_{\mathcal A} = \emptyset$ (`kaicher_JMP_submission_1.tex:193–196, 213`)

- **Source statement**: Defining $L_{\mathcal S}$ and $L_{\mathcal A}$ as the sets of column indices $L$ whose reshaped matrix slice $O_L^{[h]}$ has nonzero symmetric component $\mathcal S^{[O_L]}$ and nonzero antisymmetric component $\mathcal A^{[O_L]}$, respectively, the text states that $L_{\mathcal S} \cup L_{\mathcal A} = \{1,\dots,N_f^2\}$ and $L_{\mathcal S} \cap L_{\mathcal A} = \emptyset$.
- **Note**: While $h_{ps,qr} = h_{sp,rq}$ ensures that the flattened matrix commutes with the pair-transpose involution $\tau((p,s)) = (s,p)$ (which causes cross terms in `\eqref{p1086}` to vanish), an *arbitrary* orthogonal diagonalization of $h_{ps,qr}$ can mix degenerate symmetric and antisymmetric eigenvectors, producing columns $O_L^{[h]}$ for which both $\mathcal S^{[O_L]} \neq 0$ and $\mathcal A^{[O_L]} \neq 0$.
- **Counterexample (`Papers.arxiv_2109_09404`)**:
  - `mixedOrthogonalTwo_mem_orthogonalGroup`, `flattenTensor_sampleTensorTwo_eq_mixedOrthogonalTwo`, and `mixedOrthogonalTwo_not_disjoint_sym_skew`: exhibit a concrete $4 \times 4$ real orthogonal matrix `mixedOrthogonalTwo` diagonalizing `flattenTensor sampleTensorTwo` whose column `(1, 0)` has both `symPart ≠ 0` and `skewPart ≠ 0`.
- **Formalization**: Because `flattenTensor h` commutes with the pair-transpose involution $\tau$, its restriction to the symmetric and antisymmetric eigenspaces of $\tau$ admits an orthogonal eigenbasis adapted to $\tau$. Theorem `exists_transposeAdapted_orthogonal_diag` in [`SpectralDecomposition.lean`](Papers/arxiv_2109_09404/SpectralDecomposition.lean) constructs such a transpose-adapted orthogonal diagonalization for every eight-fold symmetric tensor, ensuring pure parity on every slice and `Disjoint L_S L_A ∧ L_S ∪ L_A = Finset.univ`.

### 3. Indices and adjoints in Eq. `\eqref{p1067}` (`kaicher_JMP_submission_1.tex:216–225`)

- **Source statement**: Alongside $\hat b_a^{(L)\dagger} = \sum_{p=1}^{N_f} U_{p,a} \hat c_p^\dagger$ in Eq. `\eqref{p1066}`, Eq. `\eqref{p1067}` writes
  $$\hat b_a^{(L)} = \begin{cases} \sum_{p=1}^{N_f} (U^\dagger)_{p,a} \hat c_p & \text{if } L \in L_{\mathcal S}, \\ \sum_{p=1}^{N_f} U_{p,a} \hat c_p & \text{if } L \in L_{\mathcal A}. \end{cases}$$
- **Note**: In the $L \in L_{\mathcal S}$ branch, the matrix indices on $U^\dagger$ are transposed (`(Uᴴ)_{p,a} = U_{a,p}^*` instead of `(Uᴴ)_{a,p} = U_{p,a}^*`), and in the $L \in L_{\mathcal A}$ branch both the transpose and the complex conjugation are missing (`U_{p,a}` instead of `U_{p,a}^*`). As written, neither branch defines the Hilbert-space adjoint of $\hat b_a^{(L)\dagger}$, fixed-$L$ canonical anticommutation relations fail, and substituting `\eqref{p1066}`–`\eqref{p1067}` into `\eqref{nm10}` fails to reproduce the normal-ordered interaction operator.
- **Counterexamples (`Papers.arxiv_2109_09404`)**:
  - `literalRotatedAnnihilateSym_fails_car_and_recovery`: exhibits a $2 \times 2$ unitary $U_S$ and real symmetric matrix $S$ on canonical Fock space `FockOp 2` for which `literalRotatedAnnihilateSym` fails CAR anticommutation and fails quadratic-sum recovery.
  - `literalRotatedAnnihilateSkew_fails_adjoint_car_and_nm10`: exhibits a real skew-symmetric matrix $\mathcal A$ and diagonalizing unitary $U_A$ on `FockOp 2` for which `literalRotatedAnnihilateSkew` fails the adjoint identity, fails CAR anticommutation, and on `sampleTensorTwo` makes the literal `\eqref{nm10}` sum evaluate on `singleParticleKet 2 0` to `0` instead of `(1 / 2 : ℂ) • singleParticleKet 2 0`.
- **Formalization**: Both branches take the true adjoint $\hat b_a^{(L)} = \sum_{p=1}^{N_f} (U^\dagger)_{a,p} \hat c_p = \sum_{p=1}^{N_f} U_{p,a}^* \hat c_p$ (`rotatedAnnihilate` in [`Defs.lean`](Papers/arxiv_2109_09404/Defs.lean)), restoring `star (rotatedAnnihilate c U a) = rotatedCreate c U a`, fixed-$L$ CAR (`isFermionicCAR_rotatedAnnihilate`), and the full low-rank decomposition theorems (`normalOrderedTwoBodyOp_eq_lowRankInteractionSum`, `exists_complex_lowRank_interaction_decomposition`, `hamiltonian_eq_lowRank`) in [`LowRankDecomposition.lean`](Papers/arxiv_2109_09404/LowRankDecomposition.lean).

## Source & Attribution

- **Title**: *Low-rank decomposition for quantum simulations with complex basis functions*
- **Author(s)**: Michael P. Kaicher
- **Copyright**: Copyright © 2021 Michael P. Kaicher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.09404 (`arXiv:2109.09404v1`); arXiv quant-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem and construction in this formalization is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.
- The compiled TeX source (`kaicher_JMP_submission_1.tex`) proves its algebraic and operator decompositions in prose (Eqs. `\eqref{mn1}`–`\eqref{mn5}`, `\eqref{int0}`–`\eqref{int2}`, `\eqref{p1059}`–`\eqref{p1090}`, `\eqref{nm4}`, `\eqref{nm10}`) and explicitly notes in Section `\ref{sum}` (`kaicher_JMP_submission_1.tex:237`) that no numerical experiments were performed.
- Three local source-statement discrepancies (`\eqref{p1079}` eigenvalue non-negativity, `L_S ∩ L_A = ∅` for arbitrary diagonalizations, and transposed/unconjugated indices in `\eqref{p1067}`) are shown not to hold as stated via counterexample on canonical carriers and replaced by sharp amended statements in `## Formalization Notes`, recovering all downstream low-rank decomposition and Trotter simulation theorems.

## Module Structure

All declarations live in `namespace Papers.arxiv_2109_09404` and are re-exported by [`Papers/arxiv_2109_09404.lean`](Papers/arxiv_2109_09404/):

- [`Defs.lean`](Papers/arxiv_2109_09404/Defs.lean): canonical anticommutation predicate `IsFermionicCAR`, number operator `numberOp`, one- and two-body Hamiltonians (`oneBodyOp`, `twoBodyOp`, `normalOrderedTwoBodyOp`, `oneBodyCorrection`, `hamiltonian`), two-electron overlap integral `twoElectronIntegral`, antisymmetrized tensor `antisymmetrizedTwoBody`, `IsEightfoldSymmetric`, flattening/slicing maps (`flattenTensor`, `unflattenSlice`, `symPart`, `skewPart`), repaired and literal rotated operators, and the canonical Fock-space operator algebra `FockOp N` instantiated via `TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates` (`isFermionicCAR_fockAnnihilate`).
- [`SymmetryAndNormalOrder.lean`](Papers/arxiv_2109_09404/SymmetryAndNormalOrder.lean): normal-ordering identity `twoBodyOp_eq_normalOrdered_add_oneBody` (`\eqref{p1060}`–`\eqref{p1061}`), integral conjugation and Fubini swap symmetries `star_twoElectronIntegral` and `twoElectronIntegral_swap` (`\eqref{int2}`), eight-fold symmetry derivation (`\eqref{int0}`, `\eqref{p1078}`), flattened matrix symmetry and tracelessness, and non-vacuity witness `exists_complex_basis_real_nonzero_eightfold` with genuinely complex basis functions.
- [`SpectralDecomposition.lean`](Papers/arxiv_2109_09404/SpectralDecomposition.lean): repaired real symmetric orthogonal diagonalization (`exists_orthogonal_diag_of_isSymm`, `flattenTensor_orthogonal_diag`), slice expansions (`eq_sum_unflattenSlice_of_diag`, `normalOrderedTwoBodyOp_eq_sum_unflattenSlice`), cross-term cancellation `cross_term_sum_eq_zero` (`\eqref{p1086}`), transpose-adapted orthogonal diagonalization `exists_transposeAdapted_orthogonal_diag` (`\eqref{p1087}`–`\eqref{p1088}`), and complex unitary diagonalizations of symmetric and skew-symmetric slices (`exists_unitary_diag_of_isSymm`, `exists_unitary_diag_of_skew`, `\eqref{p1089}`–`\eqref{p1090}`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2109_09404/ErrataCounterexamples.lean): formal counterexamples on `sampleTensorTwo`, `mixedOrthogonalTwo`, and `FockOp 2` refuting non-negativity in `\eqref{p1079}`, arbitrary-diagonalization disjointness `L_S ∩ L_A = ∅`, and the literal symmetric/antisymmetric branches of `\eqref{p1067}` and `\eqref{nm10}`.
- [`LowRankDecomposition.lean`](Papers/arxiv_2109_09404/LowRankDecomposition.lean): fixed-mode CAR preservation (`isFermionicCAR_rotatedAnnihilate`, `rotatedNumberOp_mul_self`, `commute_rotatedNumberOp`), cross-rotation CAR and non-commutativity witness `cross_rotation_car_fails_and_lowRankTerm_not_commute`, quadratic bridge `sum_quadratic_eq_sum_rotatedNumberOp`, main decomposition theorems (`normalOrderedTwoBodyOp_eq_lowRankInteractionSum`, `exists_complex_lowRank_interaction_decomposition`, `hamiltonian_eq_lowRank`), squared star-normal factorization `lowRankTerm_eq_sq_isStarNormal`, and non-vacuous positive semidefinite real-basis specialization (`exists_motta_real_lowRank_of_posSemidef`, `motta_real_lowRank_nonvacuous`).
- [`TrotterSimulation.lean`](Papers/arxiv_2109_09404/TrotterSimulation.lean): fermionic Gaussian basis-rotation unitary `fockGaussianUnitary` on `FockOp N` (via `ExteriorAlgebra.map` and `TauCeti.LinearAlgebra.ExteriorAlgebra.HermitianMetric`), conjugation identities (`fockGaussianUnitary_conj_fockCreate`, `_fockAnnihilate`, `_numberOp`, `_exp_diagLowRankTerm`), Banach-algebra Lie–Trotter norm bounds (`norm_exp_sub_one_le`, `norm_exp_sub_one_sub_le`, `norm_exp_add_sub_exp_mul_exp_le`, `norm_exp_sum_sub_prod_exp_le`), and quadratic `O(Δt^2)` Trotter error bound `trotter_lowRank_hamiltonian_error_bound` (`\eqref{mn5}`).
