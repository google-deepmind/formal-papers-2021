# Optimization of the Variational Quantum Eigensolver for Quantum Chemistry Applications

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, lemmas, theorems, algebraic
identities, and constructive $\mathbb{Z}_2$-symmetry qubit-tapering algorithm of de Keijzer,
Colussi, Škorić, and Kokkelmans (`arXiv:2102.01781v3`).

## Source & Attribution

- **Title**: *Optimization of the Variational Quantum Eigensolver for Quantum Chemistry Applications*
- **Author(s)**: R. J. P. T. de Keijzer, V. E. Colussi, B. Škorić, S. J. J. M. F. Kokkelmans
- **Copyright**: Copyright © 2021 R. J. P. T. de Keijzer, V. E. Colussi, B. Škorić, S. J. J. M. F. Kokkelmans (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.01781v3 (`arXiv:2102.01781v3`); DOI: https://doi.org/10.1116/5.0076435
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All formal mathematical definitions and claims from Sections 2, 3, and 4 of `main.tex`
(`arXiv:2102.01781v3`) are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2102_01781`, building on `Mathlib`
and `CslibFrontier` (`Cslib.Quantum.{pauliX,pauliY,pauliZ,pauliXPow,pauliZPow,pauliString}`,
`Cslib.BitString`).

Sections 1 (Introduction), 3 (trial-state hardware narrative beyond Eq. (17)), 5 (multi-qubit
entangling architectures), 6 (numerical VQE simulations on $\mathrm{H}_2$, $\mathrm{LiH}$, and
$\mathrm{H}_2\mathrm{O}$), 7 (Conclusion), and Appendix A (descriptive overview of SPSA) are
expository or empirical simulation sections without formal mathematical theorems.

### Module Structure

- `Papers/arxiv_2102_01781.lean`: umbrella entry point re-exporting all submodules.
- `Papers/arxiv_2102_01781/Pauli.lean`: Definitions 1–3 (`I, X, Y, Z`, single-qubit operators
  $\sigma^\rho_j$, full 4-phase Pauli group $P_m \le U(2^m)$ of order $4 \cdot 4^m$), and the
  binary symplectic encoding and commutation law (Section 4, Eqs. (20)–(22)).
- `Papers/arxiv_2102_01781/Operators.lean`: completeness of the $m$-fold Pauli basis and
  $2^{-m}$-normalized Frobenius expansion (Eq. (12) + counterexample), Jordan–Wigner creation and
  annihilation operators with fermionic canonical anticommutation relations (CAR), and single-qubit
  rotations with $ZXZ$ Euler decomposition (Eqs. (13)–(14) + counterexamples).
- `Papers/arxiv_2102_01781/Symmetry.lean`: Definitions 4–5 (symmetry group, center, centralizer;
  Eqs. (18)–(19)), Lemmas 1–3, VQE expectation linearity (Eq. (17)), stabilizer generator bound
  $r \le m$, binary generator and parity-check matrices $G, E$ with $\ker(E)$ characterization
  (plus counterexample for $E G^T = 0$), and the maximal abelian / maximal isotropic subgroup
  algorithms.
- `Papers/arxiv_2102_01781/Reduction.lean`: Definition 6 (`generatorTransform`), predicate
  $\Pi(\{A_n, B_n, V_n\})$ (`ReductionTriple`, `SatisfiesPi`), Lemma 4 (`lemma_four_lagrange`) via
  the paper's Lagrange subgroup chain $S_l^n$ (Eq. (28)), and Theorem 5 (`theorem_five`).
- `Papers/arxiv_2102_01781/Clifford.lean`: Clifford operators $U_i$ and $U = U_1 \cdots U_r W$
  (Eqs. (32)–(34)), counterexamples refuting $U_i \sigma^x_{q(j)} U_i^\dagger = \sigma^x_{q(j)}$ and
  $U \sigma^x_i U^\dagger = \tau_i$ when $\rho(j) = Z$, the all-$X$ special case, and the sharp
  repair $\tilde{U} = (V_1 \cdots V_r)(H_1 \cdots H_r) W$.
- `Papers/arxiv_2102_01781/Tapering.lean`: $X$-eigenbasis block diagonalization
  (`taperedHamiltonian`, `tapered_action_eq`), eigenvalue replacement on Pauli words
  (`tapered_pauliWord_eq`), end-to-end constructive qubit tapering (`z2_qubit_tapering_theorem`),
  and an unconditional 4-qubit $\to$ 2-qubit non-degenerate witness
  (`witness_four_qubit_two_symmetries`).

## Statement Mapping

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2102_01781.*`) | Notes |
| :--- | :--- | :--- |
| Definition 1: Pauli Matrices (`main.tex:166-185`) | `pauliI`, `pauliX`, `pauliY`, `pauliZ`, `PauliLabel` | Directly aliases `Cslib.Quantum.{pauliX,pauliY,pauliZ}` |
| Definition 2: $m$-fold Single Qubit Operator (`main.tex:187-191`) | `tensorProd`, `singleQubitOp`, `sigmaX`, `sigmaY`, `sigmaZ`, `sigmaOp` | Connected to `Cslib.Quantum.{pauliXPow,pauliZPow,pauliString}` |
| Definition 3: $m$-fold Pauli group $P_m$ (`main.tex:195-201`) | `pauliWord`, `pauliGroupSubgroup`, `card_pauliGroupSubgroup`, `pauliWordBasis` | Full 4-phase subgroup $P_m \le U(2^m)$ of order $4 \cdot 4^m$ |
| Jordan–Wigner transformation & CAR (`main.tex:203-216`) | `sigmaPlus`, `sigmaMinus`, `jwAnnihilate`, `jwCreate`, `jwAnnihilate_anticommute`, `jwCreate_anticommute`, `jwAnnihilate_jwCreate_anticommute` | Full fermionic CAR identities |
| Eq. (12) (`main.tex:223-231`) | `pauli_frobenius_expansion`, `pauli_frobenius_expansion_hermitian`, `frobenius_unnormalized_false` | Exact $2^{-m}$ normalization; see Formalization Notes |
| Eq. (13) (`main.tex:234-236`) | `singleQubitRot`, `singleQubitRot_mem_unitaryGroup`, `singleQubit_zxz_decomposition` | Full $ZXZ$ Euler decomposition for $U \in U(2)$ on $[0, 2\pi]^4$ |
| Eq. (14) (`main.tex:238-245`) | `rotX`, `rotY`, `rotZ`, `rotX_mem_unitaryGroup`, `rotY_mem_unitaryGroup`, `rotZ_mem_unitaryGroup`, `literal_rotX_not_unitary`, `literal_rotZ_not_unitary` | Standard unitary rotations + literal counterexamples; see Formalization Notes |
| Eq. (17) (`main.tex:264-270`) | `vqe_expectation_pauli_sum` | Linearity of expectation value over Pauli decomposition |
| Definition 4: Symmetry Group (`main.tex:280-283`) | `IsSymmetrySubgroup`, `IsSymmetryGroup` | Abelian subgroup excluding $-I$ |
| Definition 5: Center and Centralizer (Eqs. (18)–(19), `main.tex:285-295`) | `groupCenter`, `groupCentralizer`, `mem_groupCenter_iff`, `mem_groupCentralizer_iff` | `groupCenter` / `groupCentralizer` are `abbrev`s for Mathlib `Subgroup.center` / `Subgroup.centralizer` |
| Lemma 1 (`main.tex:297-304`) | `lemma_one_symmetry_commutes_hamiltonian` | Symmetry commuting with each Pauli term commutes with $H$ |
| Lemma 2 (`main.tex:306-312`) | `lemma_two_redefine_generators` | Generator replacement $\tau_j \mapsto \tau_i \tau_j$ preserves $\langle \tau_1, \dots, \tau_r \rangle$ |
| Lemma 3 (`main.tex:314-320`) | `lemma_three_commutation_of_product` | Product commutation / anticommutation relations |
| Stabilizer generator bound $r \le m$ (`main.tex:323`) | `finrank_symplecticSubspace_le`, `card_symmetryGroup_le`, `stabilizer_generator_bound` | Proved via symplectic orthogonality $\dim V + \dim V^\perp = 2m$ |
| Binary symplectic encoding & Eqs. (20)–(22) (`main.tex:326-340`) | `SymplecticVec`, `sigmaBin`, `symplecticProd`, `sigmaBin_mul_comm`, `commute_pauliElem_iff`, `anticommute_pauliElem_iff` | Exact commutation characterization via binary symplectic form |
| Matrices $G, E$ and $\ker(E)$ (`main.tex:341-362`) | `generatorMatrixG`, `parityCheckMatrixE`, `parityCheckKer`, `mem_ker_parityCheckMatrixE_iff`, `parityCheckMatrixE_mul_transpose_G_ne_zero_counterexample` | Kernel characterization + counterexample to aside $E G^T = 0$ |
| Maximal abelian subgroup algorithm (`main.tex:363-369`) | `maximalAbelianSubgroup`, `maximalAbelianSubgroup_isMaximal`, `phased_center_contains_negOne`, `maximalIsotropicSubspace`, `exists_maximal_symmetryGroup_of_hamiltonian` | Terminating finite-group algorithm + phase-free isotropic lift |
| Definition 6 (`main.tex:378-388`) | `generatorTransform`, `generatorTransform_closure`, `generatorTransform_linearIndependent`, `generatorTransform_anticommute_self`, `generatorTransform_commute_ne`, `generatorTransform_preserves_symplecticProd` | Preserves generated group, independence, and commutation invariants |
| Predicate $\Pi(\{A_n, B_n, V_n\})$ (Eq. (27), `main.tex:390-398`) | `ReductionTriple`, `SatisfiesPi`, `satisfiesPi_iff_symplecticProd` | Exact matrix and symplectic formulations |
| Lemma 4 (`main.tex:400-419`) | `lagrangeSubgroup`, `card_lagrangeSubgroup_zero`, `lagrangeSubgroup_step_card`, `lagrangeSubgroup_top_eq_bot`, `lemma_four_lagrange` | Follows the paper's exact Lagrange-index proof on $S_l^n$ (Eq. (28)) |
| Theorem 5 (`main.tex:422-451`) | `theorem_five` | Constructive induction yielding $\{A_n, B_n, V_n\}$ for all $n \le r$ |
| Eqs. (32)–(34) & Clifford diagonalization (`main.tex:455-478`) | `literalUi`, `literalUi_mem_unitaryGroup`, `literalUi_conj_sigmaX_self`, `literalUi_conj_sigmaX_ne_counterexample`, `literalU_conj_sigmaX_counterexample`, `literalU_transformed_hamiltonian_not_commute`, `literalU_conj_sigmaX_of_all_X`, `repairedU`, `repairedU_mem_unitaryGroup`, `repairedU_conj_sigmaX`, `exists_repairedU_last`, `exists_repairedU_first`, `transformed_commute_sigmaX` | Literal Eq. (33) counterexamples + sharp repair $\tilde{U} = (V_1 \cdots V_r)(H_1 \cdots H_r) W$; see Formalization Notes |
| Qubit tapering & block diagonalization (`main.tex:276, 478, 528`) | `commute_pauliWord_sigmaX_iff`, `taperedHamiltonian`, `tapered_action_eq`, `tapered_pauliWord_eq`, `tapered_isHermitian`, `z2_qubit_tapering_theorem`, `witness_four_qubit_two_symmetries` | Full $r$-qubit tapering + 4-qubit $\to$ 2-qubit witness |

## Formalization Notes

During formalization of `arXiv:2102.01781v3` (`main.tex`), five formula-level discrepancies in the
source preprint were identified, witnessed with compiling counterexamples under standard Lean
axioms, and paired with sharp repairs:

1. **Ordering of single-qubit Hadamards in Eq. (33) and $U = U_1 \cdots U_r W$ (`main.tex:464-478`,
   `arXiv:2102.01781v3`)**:
   After constructing $\{A_r, B_r, V_r\}$ satisfying $\Pi$ via Theorem 5, the preprint defines
   $U_i = V_i H_i$ (Eq. (32)) with $V_i = (\sigma^{\rho(i)}_{q(i)} + \tau_i)/\sqrt{2}$ and
   $H_i = (\sigma^z_{q(i)} + \sigma^x_{q(i)})/\sqrt{2}$ when $\rho(i) = Z$ ($H_i = I$ when
   $\rho(i) = X$), and states in Eq. (33) (`main.tex:466-467`) that
   $U_i^\dagger U_i = 1$, $U_i \sigma^x_{q(i)} U_i^\dagger = \tau_i$, and
   $U_i \sigma^x_{q(j)} U_i^\dagger = \sigma^x_{q(j)}$ for $j \neq i$, concluding
   $U \sigma^x_i U^\dagger = \tau_i$ for the interleaved product $U = U_1 \cdots U_r W$
   (`main.tex:472, 478`). While the first two identities hold unconditionally
   (`Papers.arxiv_2102_01781.literalUi_mem_unitaryGroup`,
   `Papers.arxiv_2102_01781.literalUi_conj_sigmaX_self`), the off-diagonal relation
   $U_i \sigma^x_{q(j)} U_i^\dagger = \sigma^x_{q(j)}$ holds in general only when $\rho(j) = X$,
   since $\Pi$ ensures $[\tau_i, \sigma^{\rho(j)}_{q(j)}] = 0$ rather than
   $[\tau_i, \sigma^x_{q(j)}] = 0$. On the concrete 2-qubit symmetry group
   $S = \langle X \otimes Z, Z \otimes X \rangle$ with $q = \mathrm{id}$ and $\rho = (Z, Z)$
   (`Papers.arxiv_2102_01781.ceGroup_isSymmetryGroup`,
   `Papers.arxiv_2102_01781.ceTriple_satisfiesPi`), we prove:
   - `Papers.arxiv_2102_01781.literalUi_conj_sigmaX_ne_counterexample`:
     $U_0 \sigma^x_{q(1)} U_0^\dagger \neq \sigma^x_{q(1)}$ (in fact it equals $Y \otimes Y$);
   - `Papers.arxiv_2102_01781.literalU_conj_sigmaX_counterexample`:
     $U \sigma^x_1 U^\dagger = -(X \otimes X) \neq Z \otimes X = \tau_1$;
   - `Papers.arxiv_2102_01781.literalU_transformed_hamiltonian_not_commute`: for the
     $S$-commuting Hamiltonian $H = X \otimes Z + Z \otimes X$, $U^\dagger H U$ does not commute
     with $\sigma^x_1$.

   *Sharp repair*: Factoring $U_i = V_i H_i$ and applying all single-qubit Hadamards before the
   symmetry-rotation layer, $\tilde{U} = (V_1 \cdots V_r)(H_1 \cdots H_r) W$
   (`Papers.arxiv_2102_01781.repairedU`), restores unitarity and the exact conjugation
   $\tilde{U} \sigma^x_{e^{-1}(q(i))} \tilde{U}^\dagger = \tau_i$ for arbitrary
   $\rho : \mathrm{Fin}\,r \to \{X, Z\}$
   (`Papers.arxiv_2102_01781.repairedU_mem_unitaryGroup`,
   `Papers.arxiv_2102_01781.repairedU_conj_sigmaX`,
   `Papers.arxiv_2102_01781.exists_repairedU_last`,
   `Papers.arxiv_2102_01781.exists_repairedU_first`,
   `Papers.arxiv_2102_01781.z2_qubit_tapering_theorem`). In the all-$X$ special case
   ($\forall i,\, \rho(i) = X$), $\tilde{U}$ coincides with $U_1 \cdots U_r W$ verbatim
   (`Papers.arxiv_2102_01781.literalU_conj_sigmaX_of_all_X`).

2. **Aside $E G^T = 0$ (`main.tex:359`, `arXiv:2102.01781v3`)**:
   With rows of $G$ given by $(a_x^i \mid a_z^i)$ and rows of $E$ by $(a_z^i \mid a_x^i)$, the
   $(i, j)$-entry of $E G^T$ over $\mathbb{F}_2$ is the symplectic inner product $a^i \times a^j$,
   which vanishes iff the Pauli terms of $H$ pairwise commute. For the 1-qubit Hamiltonian
   $H = X + Z$, $(E G^T)_{0,1} = 1 \neq 0$
   (`Papers.arxiv_2102_01781.parityCheckMatrixE_mul_transpose_G_ne_zero_counterexample`). The
   kernel characterization actually used by the tapering algorithm,
   $b \in \ker(E) \iff \forall j,\, [\sigma(b), \sigma^j] = 0$, holds unconditionally
   (`Papers.arxiv_2102_01781.mem_ker_parityCheckMatrixE_iff`).

3. **Phase-free quotient in the maximal abelian subgroup algorithm (`main.tex:276, 363-369`,
   `arXiv:2102.01781v3`)**:
   Inside the 4-phase Pauli group $P_m$, every non-abelian subgroup $G \le P_m$ contains $-I$ in
   its center (`Papers.arxiv_2102_01781.phased_center_contains_negOne`), so initializing
   $A := Z(G)$ directly in phased $P_m$ would violate the Definition 4 condition $-I \notin S$.
   Following the preprint's phase-free convention (`main.tex:276`), we formalize both the general
   finite-group maximal abelian algorithm (`Papers.arxiv_2102_01781.maximalAbelianSubgroup`,
   `Papers.arxiv_2102_01781.maximalAbelianSubgroup_isMaximal`) and its phase-free isotropic
   counterpart in $\ker(E) \le \mathbb{F}_2^{2m}$
   (`Papers.arxiv_2102_01781.maximalIsotropicSubspace`), whose basis lifts to Hermitian Pauli
   words generating a genuine symmetry group $S \le P_m$ with $-I \notin S$ and $r \le m$
   (`Papers.arxiv_2102_01781.exists_maximal_symmetryGroup_of_hamiltonian`).

4. **Frobenius expansion normalization (Eq. (12), `main.tex:224-231`, `arXiv:2102.01781v3`)**:
   Because $\operatorname{tr}(P_w^\dagger P_w) = 2^m$, the Pauli decomposition carries the
   normalization factor $2^{-m}$ (`Papers.arxiv_2102_01781.pauli_frobenius_expansion`,
   `Papers.arxiv_2102_01781.pauli_frobenius_expansion_hermitian`); omitting $2^{-m}$ yields
   $2 I \neq I$ for $m = 1, H = I$ (`Papers.arxiv_2102_01781.frobenius_unnormalized_false`).

5. **Factor $-i$ in single-qubit rotations $X_\phi, Z_\phi$ (Eq. (14), `main.tex:240-245`,
   `arXiv:2102.01781v3`)**:
   The printed formulas $X_\phi = \cos(\phi/2) I + \sin(\phi/2) X$ and
   $Z_\phi = \cos(\phi/2) I + \sin(\phi/2) Z$ omit the imaginary factor $-i$ present in $Y_\phi$,
   and fail to be unitary at $\phi = \pi/2$
   (`Papers.arxiv_2102_01781.literal_rotX_not_unitary`,
   `Papers.arxiv_2102_01781.literal_rotZ_not_unitary`). Restoring $-i$ gives the standard
   unitary rotations (`Papers.arxiv_2102_01781.rotX`, `rotY`, `rotZ`, `singleQubitRot`) which
   satisfy the $ZXZ$ Euler decomposition of Eq. (13)
   (`Papers.arxiv_2102_01781.singleQubit_zxz_decomposition`).

Additionally, in the closing sentence of the proof of Lemma 3 (`main.tex:320`), "anti-commute"
appears where the lemma statement (`main.tex:315`) and preceding derivation establish commutation;
`Papers.arxiv_2102_01781.lemma_three_commutation_of_product` formalizes the stated lemma.
