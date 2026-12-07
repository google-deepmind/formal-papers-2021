# Golden States in Resource Theory of Superposition (`arXiv:2111.05690v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hüseyin Talha Şenyaşa and Gökhan Torun, *"Golden states in resource theory of superposition"*, `arXiv:2111.05690v2` (*Phys. Rev. A* 105, 042410 (2022)).

## Formalization Notes

The notes below record four statement refinements encountered while formalizing
Hüseyin Talha Şenyaşa and Gökhan Torun, *"Golden states in resource theory of superposition"*,
`arXiv:2111.05690v2` (`GoldenStates_RTofSuperposition_Revised2.tex`,
*Phys. Rev. A* 105, 042410 (2022)). Each item cites the exact compiled source location in
`arXiv:2111.05690v2` and pairs a compiling counterexample on canonical Hilbert-space carriers
under the paper's standing assumptions with the corresponding amended theorem.

---

### 1. Proposition 2 (``, Section IV.A, lines 404–406): Orthonormal Qubit Case $\langle c_1 | c_2 \rangle = 0$

- **Source statement (`arXiv:2111.05690v2`, `GoldenStates_RTofSuperposition_Revised2.tex`, lines 404–406)**:
  Proposition 2 states that for a Gram matrix $G$ constructed from linearly independent normalized
  basis states $\{\ket{c_1}, \ket{c_2}\}$, *"the eigenvector $\vec{\psi}$ corresponding to the
  minimum eigenvalue $\lambda_{\min}$ is then a maximal state."*
- **Mathematical note**:
  Linearly independent normalized qubit bases include the orthonormal case
  $\langle c_1 | c_2 \rangle = 0$ ($s = 0$, also discussed at lines 426–437). When
  $\langle c_1 | c_2 \rangle = 0$, $G = I_2$ has $\lambda_{\min} = 1$ with multiplicity $2$, so
  every nonzero coordinate vector — in particular $\vec{\psi} = (1, 0)^{\mathsf{T}}$ representing
  the superposition-free basis state $\ket{c_1}$ — is a normalized $\lambda_{\min}$-eigenvector.
  Because superposition-free channels map free states to free states
  (`Papers.arxiv_2111_05690.IsSuperpositionFreeChannel.maps_free_to_free`), $\ket{c_1}$ cannot
  be converted into $(\ket{c_1} + \ket{c_2})/\sqrt{2}$.
- **Counterexample**:
  `Papers.arxiv_2111_05690.proposition2_orthonormal_counterexample` (and arbitrary-space form
  `Papers.arxiv_2111_05690.not_isMaximalSuperpositionState_orthonormal_basis_vec`) in
  `Papers/arxiv_2111_05690/QubitMaximal.lean`.
- **Amended theorems**:
  `Papers.arxiv_2111_05690.proposition2_qubit_maximal` proves that whenever
  $\langle c_1 | c_2 \rangle \neq 0$, the $\lambda_{\min}$-eigenspace is one-dimensional and every
  normalized $\lambda_{\min}$-eigenvector is maximal;
  `Papers.arxiv_2111_05690.proposition2_qubit_maximal_of_majorization` proves that including the
  uniform majorization condition $\tilde{\psi}_i = 1 / 2$ yields maximality for all linearly
  independent normalized qubit bases including $s = 0$; and
  `Papers.arxiv_2111_05690.exists_qubit_maximal_state` proves that every linearly independent
  normalized qubit basis admits a maximal superposition state.

---

### 2. Section IV.B, Eq. (40) (Lines 519–521): Sign in the First $(1 + s)$-Eigenvector

- **Source statement (`arXiv:2111.05690v2`, `GoldenStates_RTofSuperposition_Revised2.tex`, lines 514–521, Eq. (40))**:
  For the normalized linearly independent qutrit basis with $\langle c_1 | c_2 \rangle = -s$ and
  $\langle c_1 | c_3 \rangle = \langle c_2 | c_3 \rangle = s$ ($s \in (-1, 1 / 2)$), Eq. (40)
  (lines 519–521) lists $\vec{x}_1 = (1, 0, -1)^{\mathsf{T}}$,
  $\vec{x}_2 = (1, -1, 0)^{\mathsf{T}}$, and $\vec{x}_3 = (1, 1, -1)^{\mathsf{T}}$ for the
  eigenvalues $\lambda_1 = \lambda_2 = 1 + s$ and $\lambda_3 = 1 - 2s$.
- **Mathematical note**:
  For $G = \begin{psmallmatrix} 1 & -s & s \\ -s & 1 & s \\ s & s & 1 \end{psmallmatrix}$, the
  second component of $G (1, 0, -1)^{\mathsf{T}}$ is $-2 s$, whereas the second component of
  $(1 + s)(1, 0, -1)^{\mathsf{T}}$ is $0$; hence $(1, 0, -1)^{\mathsf{T}}$ is not an eigenvector
  of $G$ for any $s \neq 0$. Replacing $\vec{x}_1 = (1, 0, -1)^{\mathsf{T}}$ by
  $(1, 0, 1)^{\mathsf{T}}$ alongside the retained eigenvector
  $\vec{x}_2 = (1, -1, 0)^{\mathsf{T}}$ spans the two-dimensional $(1 + s)$-eigenspace, and
  Eq. (41) (`\eqref{GU-3dim-positive}`, which uses $\vec{x}_3 = (1, 1, -1)^{\mathsf{T}}$) is
  unaffected.
- **Counterexample**:
  `Papers.arxiv_2111_05690.qutrit_signed_inner_eq40_counterexample` ($s = 1 / 4$) in
  `Papers/arxiv_2111_05690/QutritNonexistence.lean`.
- **Formalized statement**:
  `Papers.arxiv_2111_05690.qutrit_signed_inner_eigensystem` in
  `Papers/arxiv_2111_05690/QutritMaximal.lean`.

---

### 3. Section IV.B (``, Lines 541–545): Complex Candidate at $s = 1 / 2$ vs. True Nonexistence

- **Source statement (`arXiv:2111.05690v2`, `GoldenStates_RTofSuperposition_Revised2.tex`, lines 541–545, Eq. (44))**:
  At equal qutrit overlaps $\langle c_1 | c_2 \rangle = \langle c_1 | c_3 \rangle =
  \langle c_2 | c_3 \rangle = 1 / 2$ ($\lambda_{\min} = 1 / 2$ of multiplicity $2$), the text
  writes candidate $\lambda_{\min}$-eigenvectors as $\mathcal{N}(a_1 + a_2, -a_2, -a_1)^{\mathsf{T}}$
  with $\mathcal{N} = (a_1^2 + a_1 a_2 + a_2^2)^{-1/2}$ and states that *"a state in this form
  cannot satisfy $\tilde{\psi}_i = 1 / d$ for all $i = 1, 2, 3$ for any $a_1$ and $a_2$.
  Therefore, there is no maximal state for $s = 1 / 2$, i.e., the inner product setting
  $\langle c_1 | c_2 \rangle = \langle c_1 | c_3 \rangle = \langle c_2 | c_3 \rangle = 1 / 2$
  violates Proposition 1."*
- **Mathematical note**:
  For real scalars $a_1, a_2 \in \mathbb{R}$ (matching the real normalization expression for
  $\mathcal{N}$), no vector in the $1 / 2$-eigenspace satisfies $\tilde{\psi}_i = 1 / 3$. Over the
  paper's general complex coordinate space $\psi \in \mathbb{C}^3$ (Eq.
  `\eqref{eq-ch2:superposition-state}`, line 127), however, setting
  $\omega = -1/2 + i\sqrt{3}/2$ yields the normalized $1 / 2$-eigenvector
  $\vec{\psi} = \sqrt{2/3}\,(1, \omega, \omega^*)^{\mathsf{T}}$ (with $a_1 = -\omega^*$,
  $a_2 = -\omega$, $a_1 + a_2 = 1$), which satisfies both $G\vec{\psi} = \lambda_{\min}\vec{\psi}$
  and $\tilde{\psi}_i = \frac{1}{2}|\psi_i|^2 = \frac{1}{3}$ for all $i$. Even so, testing full
  superposition-rank pure-state conversions to both $\sqrt{2/3}\,(1, \omega, \omega^*)^{\mathsf{T}}$
  and $\frac{1}{\sqrt{3}}\,(2, -1, -1)^{\mathsf{T}}$ proves that **no** state in $\mathbb{C}^3$ is
  maximal at $s = 1 / 2$ under arbitrary superposition-free channels, confirming the main
  nonexistence claim at $s = 1 / 2$ while showing that Proposition 1 is not sufficient in
  dimension $3$ (cf. the conjecture at lines 388–390).
- **Counterexamples**:
  `Papers.arxiv_2111_05690.qutrit_half_complex_prop1_counterexample` and
  `Papers.arxiv_2111_05690.qutrit_prop1_not_sufficient` in
  `Papers/arxiv_2111_05690/QutritNonexistence.lean`.
- **Amended theorems**:
  `Papers.arxiv_2111_05690.qutrit_half_no_real_prop1` (real $a_1, a_2 \in \mathbb{R}$ exclusion)
  and `Papers.arxiv_2111_05690.qutrit_half_no_maximal_state` (unconditional nonexistence of
  uniform-protocol, pure-state, and mixed-state maximal superposition states over $\mathbb{C}^3$
  at $s = 1 / 2$) in `Papers/arxiv_2111_05690/QutritNonexistence.lean`.

---

### 4. Section IV.B, Lines 559–575 (Eqs. (45)–(47)): Qutrit Eigenvalue Degeneracy and Spectral Parametrization

- **Source statement (`arXiv:2111.05690v2`, `GoldenStates_RTofSuperposition_Revised2.tex`, lines 559–575, Eqs. (45)–(47))**:
  Lines 559–560 state that *"a Gram matrix must necessarily have degenerate eigenvalues to admit a
  maximal state."* Writing $G = \sum_{i=1}^3 \lambda_i \vec{x}_i \vec{x}_i^\dagger$ (Eq. (45)) with
  $\vec{x}_1$ of the Corollary 1 equal-modulus form, Eq. (46) (lines 566–571) states
  $G_{11} = G_{22} = \frac{1}{6}(2\lambda_1 + 3\lambda_2 + \lambda_3)$ and
  $G_{33} = \frac{1}{3}(\lambda_1 + 2\lambda_3)$ to deduce $\lambda_2 = \lambda_3 =
  (3 - \lambda_1)/2$ from $G_{ii} = 1$, and Eq. (47) (lines 573–575) writes
  $\mathcal{G} = \{\sum_{i=1}^3 \lambda_i \vec{x}_i \vec{x}_i^\dagger \mid \lambda_1 \in (0, 1)\}$.
- **Mathematical note**:
  (a) Over $\mathbb{C}^3$, the discrete Fourier orthonormal basis
  $\vec{y}_0 = \frac{1}{\sqrt{3}}(1,1,1)^{\mathsf{T}}$,
  $\vec{y}_1 = \frac{1}{\sqrt{3}}(1,\omega,\omega^*)^{\mathsf{T}}$,
  $\vec{y}_2 = \frac{1}{\sqrt{3}}(1,\omega^*,\omega)^{\mathsf{T}}$ with distinct positive
  eigenvalues $(\lambda_1, \lambda_2, \lambda_3) = (1/2, 1, 3/2)$ defines a positive-definite
  circulant Gram matrix $G$ with unit diagonal entries $G_{11} = G_{22} = G_{33} = 1$ (which does
  not satisfy the real-complement diagonal formula of Eq. (46)). Although this basis admits no
  uniform-protocol maximal state (where $S_1$ weights all six permutations in $S_3$ equally), its
  normalized $\lambda_{\min}$-eigenvector $\vec{\psi} = \sqrt{2/3}\,(1,1,1)^{\mathsf{T}}$ **is**
  both a pure-state and a mixed-state maximal superposition state under general superposition-free
  channels (via the three cyclic-permutation Kraus operators combined with $S_2$ rank-one Kraus
  operators), showing that eigenvalue degeneracy is not necessary under general superposition-free
  channels. Requiring uniform-protocol maximality forces the $S_2$-residual at
  $\vec{\phi} = \vec{\psi}$ to vanish, proving $G = \mathrm{equiangularPhaseGram}(u, r)$ and hence
  the two-fold degenerate eigenvalue spectrum $(\lambda_1, (3 - \lambda_1)/2, (3 - \lambda_1)/2)$.
  (b) In Eq. (47), an arbitrary orthonormal basis $\{\vec{x}_i\}$ need not satisfy $G_{ii} = 1$
  unless the Corollary 1 uniform-modulus condition $|(\vec{x}_1)_k| = 1/\sqrt{3}$ on the
  $\lambda_1$-eigenvector (along with $\lambda_2 = \lambda_3 = (3 - \lambda_1)/2$) is included.
- **Counterexamples**:
  `Papers.arxiv_2111_05690.qutrit_dft_nondegenerate_counterexample` and
  `Papers.arxiv_2111_05690.qutrit_eq47_non_unit_diag_counterexample` in
  `Papers/arxiv_2111_05690/QutritDegeneracy.lean`.
- **Amended theorems**:
  `Papers.arxiv_2111_05690.qutrit_canonical_eigenbasis_diag`,
  `Papers.arxiv_2111_05690.qutrit_uniformProtocolMaximal_degeneracy`, and
  `Papers.arxiv_2111_05690.qutrit_gram_spectral_parametrization` (via the general $d \ge 2$
  characterization `Papers.arxiv_2111_05690.isUniformProtocolMaximal_iff_equiangularPhaseGram`)
  in `Papers/arxiv_2111_05690/QutritDegeneracy.lean`.

## Source & Attribution

- **Title**: *Golden states in resource theory of superposition*
- **Author(s)**: Hüseyin Talha Şenyaşa, Gokhan Torun (published as Gökhan Torun)
- **Copyright**: Copyright © 2021 Hüseyin Talha Şenyaşa, Gokhan Torun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05690 (`arXiv:2111.05690v2`); DOI: https://doi.org/10.1103/PhysRevA.105.042410; Phys. Rev. A 105, 042410 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, corollaries, analytical figure/table properties, and proofs in `arXiv:2111.05690v2` (Sections II–IV, including Propositions 1–3, Corollary 1, Figures 1–3, and Table I) are formalized in `namespace Papers.arxiv_2111_05690` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses. Four statement refinements in `arXiv:2111.05690v2` are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2111_05690.lean`](Papers/arxiv_2111_05690/) — top-level umbrella module exporting all paper modules.
- [`Defs.lean`](Papers/arxiv_2111_05690/Defs.lean) — Section II definitions and operator theory: nonorthogonal basis expansions (`ketVec`), biorthogonal dual basis (`dualBasis`), Gram matrix (`superpositionGramMatrix`), Rayleigh quotient bounds (`minEigenvalue_le_rayleighQuotient`, `inv_maxEigenvalue_le_sum_norm_sq`, `sum_norm_sq_le_inv_minEigenvalue`, `one_sub_minEigenvalue_mul_sum_norm_sq_nonneg`), free superposition states (`IsFreeSuperpositionState`), superposition-free Kraus operators and trace-preserving channels (`IsSuperpositionFreeKrausOp`, `isTracePreservingKraus_iff_matrix`, `IsSuperpositionFreeChannel`), deterministic convertibility (`SuperpositionConvertible`), and pure-to-mixed maximal-state reduction (`IsMaximalSuperpositionState.isMixedMaximalSuperpositionState`).
- [`UniformProtocol.lean`](Papers/arxiv_2111_05690/UniformProtocol.lean) — Sections II–III uniform $S_1 \cup S_2$ conversion protocol: scaled permutation matrices (`uniformProtocolS1Matrix`), row-supported $S_2$ matrices (`IsS2RowSupportedMatrix`), uniform-protocol convertibility and maximality (`IsUniformProtocolConvertible`, `IsUniformProtocolMaximal`), majorization vector (`majorizationVec`), uniform doubly stochastic matrix (`uniformDoublyStochastic`, `uniformDoublyStochastic_mulVec_majorizationVec`), and $S_1$/$S_2$ completeness sum identities (`uniformS1GramSum_diag`, `uniformS1GramSum_offDiag`, `sum_s2_conjTranspose_mul_gram_mul`).
- [`NecessaryCondition.lean`](Papers/arxiv_2111_05690/NecessaryCondition.lean) — Section III necessary conditions and $S_2$ residual theory: Proposition 1 (`proposition1_necessary_condition`), Corollary 1 and its orthonormal coherence limit (`corollary1_norm_sq_eq`, `corollary1_maximal_state_form`, `corollary1_orthonormal_limit`), $S_2$ rank-one factorization (`exists_s2_matrices_of_posSemidef_mulVec_zero`, `isUniformProtocolMaximal_of_residual_posSemidef`), and residual matrix entries (`residual_diag_eq`, `residual_offDiag_eq`, `residual_mulVec_self_eq_zero`).
- [`ResourceMonotones.lean`](Papers/arxiv_2111_05690/ResourceMonotones.lean) — Section III and Section IV resource measures and overlaps: $l_1$-norm of superposition (`l1Superposition`, `l1Superposition_rankOne_le`, `l1Superposition_rankOne_eq_of_prop1`, `l1Superposition_orthonormal_eq`), relative entropy of superposition (`relativeEntropyOfSuperposition`, `relativeEntropyOfSuperposition_le`, `relativeEntropyOfSuperposition_rankOne_eq_of_prop1`, `relativeEntropyOfSuperposition_orthonormal_eq`), and constant-trace free-state overlaps (`constant_trace_rankOne_of_prop1`, `constant_trace_free_of_prop1`).
- [`GeneralDimension.lean`](Papers/arxiv_2111_05690/GeneralDimension.lean) — Section IV.C general $d$-dimensional golden states: Gram basis realization (`exists_basis_of_posDef_diag_eq_one`), equiangular phase-modulated Gram family (`equiangularPhaseGram`, `equiangularPhaseMaximalVec`, `equiangular_phase_maximal_state`), and Proposition 3 (`psiPlusD`, `proposition3_d_dim_maximal_state`, `l1Superposition_psiPlusD`, `relativeEntropyOfSuperposition_psiPlusD`, `constant_trace_psiPlusD`, `exists_proposition3_basis`).
- [`QubitMaximal.lean`](Papers/arxiv_2111_05690/QubitMaximal.lean) — Section IV.A qubit systems: $2 \times 2$ Gram eigensystem, Proposition 2 (`proposition2_qubit_maximal`, `proposition2_qubit_maximal_of_majorization`, `proposition2_orthonormal_counterexample`), real and complex overlap golden states (`psi2Minus`, `psi2Plus`, `phi2Minus`, `phi2Plus`, `qubit_real_maximal_neg`, `qubit_real_maximal_pos`, `qubit_complex_inner_maximal_minus`, `qubit_complex_inner_maximal_plus`), Figure 1 $l_1$-norm strict optimality (`l1Superposition_psi2Minus_le`, `l1Superposition_psi2Plus_le`), universal qubit existence (`exists_qubit_maximal_state`), and Figure 2 Bloch-sphere orientation invariance (`bloch_sphere_unitary_invariance`, `bloch_sphere_four_fifths_witness`).
- [`QutritMaximal.lean`](Papers/arxiv_2111_05690/QutritMaximal.lean) — Section IV.B positive qutrit results: $3 \times 3$ Gram determinant criterion (`superpositionGramMatrix_fin_three_det`, `linearIndependent_fin_three_iff_inner_ineq`), equal and signed real overlap families (`psi3Plus`, `psi3Minus`, `qutrit_equal_inner_maximal`, `qutrit_signed_inner_maximal`), Figure 3 $l_1$-norm strict optimality (`l1Superposition_psi3Plus_le`, `l1Superposition_psi3Minus_le`), and all nine Table I qutrit golden-unit families plus the complex-conjugate setting (`table1_row1_maximal`–`table1_row9_maximal`, `table1_row9_conj_maximal`, `exists_table1_basis`).
- [`QutritNonexistence.lean`](Papers/arxiv_2111_05690/QutritNonexistence.lean) — Section III full-rank Kraus dichotomy (`IsMaximalSuperpositionState.coord_ne_zero`, `full_superposition_rank_kraus_dichotomy`, `general_channel_full_rank_norm_sq_ge`), signed-eigenvector counterexample (`qutrit_signed_inner_eq40_counterexample`), and Section IV.B $s = 1 / 2$ analysis (`qutrit_half_eigensystem`, `qutrit_half_no_real_prop1`, `qutrit_half_complex_prop1_counterexample`, `qutrit_half_no_maximal_state`, `qutrit_prop1_not_sufficient`).
- [`QutritDegeneracy.lean`](Papers/arxiv_2111_05690/QutritDegeneracy.lean) — Exact $d \ge 2$ uniform-protocol characterization (`isUniformProtocolMaximal_iff_equiangularPhaseGram`) and Section IV.B $d = 3$ eigenvalue-degeneracy and Gram-matrix spectral parametrization (`qutrit_canonical_eigenbasis_diag`, `qutrit_dft_nondegenerate_counterexample`, `qutrit_eq47_non_unit_diag_counterexample`, `qutrit_uniformProtocolMaximal_degeneracy`, `qutrit_gram_spectral_parametrization`).

## Supporting Foundation Modules

- `PaperLib.LinearAlgebra.QuantumInformation.KrausChannel` — Kraus operator channels, trace preservation, convex channel combinations, and pure-state rank-one extreme-point rigidity.
- `PaperLib.Analysis.Matrix.HermitianRayleigh` — Hermitian Rayleigh-quotient bounds, inverse-eigenvalue elliptic constraints, eigenvector equality characterizations, and positive-semidefinite rank-one outer-product decomposition.
- `PaperLib.LinearAlgebra.Matrix.DiagDominant` — Diagonal dominance and positive semidefiniteness of Hermitian diagonally dominant matrices.
