# Prime Factorization Using Quantum Variational Imaginary Time Evolution (`arXiv:2107.10196`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in *Prime Factorization Using Quantum Variational
Imaginary Time Evolution* by Raja Selvarajan, Vivek Dixit, Xingshan Cui, Travis S. Humble, and
Sabre Kais (`arXiv:2107.10196`).

All declarations live inside `namespace Papers.arxiv_2107_10196` and are proved with zero
`sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Conventions

- **Covered mathematical results**: Every mathematical definition, derivation, worked-example
  calculation, circuit-initialization identity, and asymptotic complexity bound in the paper is
  formalized — spanning Section 2 (QITE, thermal states, Wick-rotated Schrödinger equation,
  McLachlan variational equations, Pauli rotation parameter-shift derivatives, forward-Euler
  update), Section 3 (binary/spin factoring Hamiltonian and large-`τ` convergence to exact
  factorizations), Section 4 (`N = 15 = 5 × 3` Hamiltonian, unique ground state `|110⟩`, spectral
  gap `36`, and `> 90%` ground-state probability at `T = 1`), Section 5 (`R_y`+CNOT real-amplitude
  ansatz, `F = 4 M`, and `∑_j F_{ij} θ̇_j = -2 ∂_i ⟨H⟩`), Section 7 (exact uniform-superposition
  initialization via base-layer `R_y(π/2)` and remaining angles `0`), Appendix A (McLachlan
  variational derivation), and Appendix B (`[n(n + 1)/2]² + 1` five-family monomial count and
  `O(n⁵ d)` per-iteration circuit complexity for `d = O(n³)`).
- **Empirical sections outside formal scope**: Sections 6 and 7 (`main.tex:211–348`) report
  numerical Qiskit QASM / NumPy simulations (5–9 qubits, Table 1) and IBMQ-lima 5-qubit hardware
  experiments rather than mathematical theorems; aside from the Section 7 uniform-superposition
  initialization identity (`main.tex:339`, proved in `ansatzState_uniform_init`), those empirical
  plots and hardware runs are outside the scope of formal proof.
- **Bit-length and spin-operator conventions**:
  - In Section 3 (`main.tex:124`), the expansion of `p` prints `2^0 q_0` at the end where `2^0 p_0`
    is intended, and `main.tex:129` refers to "`N - 1` qubits" where bit-length `n - 1` bits
    (`n - 2` free qubits per factor with bit `0` fixed to `1`, for `2^(n - 1) ≤ N < 2^n`) excludes
    the trivial factorizations `(N, 1)` and `(1, N)` (`odd_biprime_factor_bounds`).
  - Under the paper's convention `b_i = (s_i + 1) / 2` (`s_i = +1 ↦ b_i = 1`, `s_i = -1 ↦ b_i = 0`,
    `main.tex:129, 170`), the computational-basis spin operator with eigenvalue `+1` on `|1⟩` and
    `-1` on `|0⟩` is `spinOp i = -pauliZPow (Pi.single i true)` (`-Z_i`), under which the unique
    ground state of `N = 15` is `sol15 = ![false, true, true]` (`|110⟩` in big-endian ket order,
    `x_0 = 0, x_1 = 1, x_2 = 1`, `main.tex:173–179`).

## Module Structure

| Module | Summary |
| :--- | :--- |
| [`Papers/arxiv_2107_10196.lean`](Papers/arxiv_2107_10196/) | Public re-export entrypoint |
| [`Papers/arxiv_2107_10196/Defs.lean`](Papers/arxiv_2107_10196/Defs.lean) | Shared quantum-state and Pauli-rotation definitions (`expectation`, `IsRealAmplitude`, `HasRealEntries`, `uniformSuperposition`, `rotX`/`rotY`/`rotZ`, `rotXGate`/`rotYGate`/`rotZGate`) |
| [`Papers/arxiv_2107_10196/QiteDynamics.lean`](Papers/arxiv_2107_10196/QiteDynamics.lean) | Gibbs states (`gibbsState`), QITE states (`qiteState`), Wick-rotated Schrödinger equation, energy monotonicity, spectral ground-state convergence, and Pauli rotation `π`-shift calculus |
| [`Papers/arxiv_2107_10196/VariationalQfi.lean`](Papers/arxiv_2107_10196/VariationalQfi.lean) | McLachlan variational derivation (`mclachlanObj`, `mclachlanMatrix`, `mclachlanRHS`, Appendix A), `F = 4 M` and QFI–gradient equivalence (`qfiMatrix`, Section 5), forward-Euler equivalence (`eulerUpdate`), and `R_y`+CNOT ansatz with uniform initialization |
| [`Papers/arxiv_2107_10196/Factorization.lean`](Papers/arxiv_2107_10196/Factorization.lean) | Pauli-spin factoring Hamiltonian (`factorCost`, `oddBinVal`, `spinOp`, `factorHamiltonian`), spectrum & QITE convergence (Section 3), worked `N = 15` example & `> 90%` bound (Section 4), Appendix B `O(n⁵ d)` circuit complexity, and joint non-vacuity witness |

## Paper-to-Lean Map

| Paper location (`main.tex`) | Mathematical claim | Lean declaration(s) in `Papers.arxiv_2107_10196` |
| :--- | :--- | :--- |
| §2 (`main.tex:69`) | Gibbs thermal state `ρ_{T=1/τ} = e^{-Hτ} / Tr[e^{-Hτ}]` is a density matrix; maximally mixed at `τ = 0` | `gibbsState`, `isDensityMatrix_gibbsState`, `gibbsState_zero` |
| §2 Eqs. (1)–(2) (`main.tex:72–79`) | Normalized QITE state `|ψ(τ)⟩ = N(τ) e^{-Hτ}|ψ(0)⟩` satisfies `∂_τ|ψ(τ)⟩ = -(H - E_τ)|ψ(τ)⟩`, monotonic `E_τ`, and `τ → ∞` ground-state projection | `qiteState`, `qiteNormFactor_eq_inv_norm`, `norm_qiteState`, `hasDerivAt_qiteState`, `hasDerivAt_expectation_qiteState`, `antitone_expectation_qiteState`, `tendsto_qiteState_groundProj`, `tendsto_expectation_qiteState_groundEnergy` |
| §2 (`main.tex:103`) | Pauli rotation exponentials and `π`-shift derivatives `d/dθ R_α(θ) = (1/2) R_α(θ + π)` | `rotX_eq_exp`, `rotY_eq_exp`, `rotZ_eq_exp`, `hasDerivAt_toEuclideanCLM_rotX`, `hasDerivAt_toEuclideanCLM_rotY`, `hasDerivAt_toEuclideanCLM_rotZ`, `hasDerivAt_rotY_apply` |
| §2 Eqs. (4)–(7) & App. A Eqs. (20)–(25) (`main.tex:88–109, 368–403`) | McLachlan variational principle `δ‖(∂_τ + H - E_τ)|ϕ⟩‖ = 0 ⇔ M θ̇ = C`, unique minimizer `M⁻¹ C`, and forward-Euler update | `mclachlanMatrix_isSymm`, `mclachlanMatrix_posSemidef`, `mclachlanObj_eq_expand`, `hasDerivAt_mclachlanObj_dir`, `mclachlanObj_isMinOn_iff`, `mclachlan_qite_isMinOn_iff`, `mclachlan_unique_minimizer_of_isUnit`, `eulerUpdate_zero_and_hasDerivAt`, `mclachlan_unsigned_rhs_counterexample` |
| §3 Eqs. (8)–(10) (`main.tex:117–135`) | Cost `H(p, q) = (N - p q)²`, odd-factor bit-length reduction excluding `(N, 1)`, diagonal Pauli-spin Hamiltonian, and QITE convergence to solutions | `factorCost_nonneg`, `factorCost_eq_zero_iff`, `odd_biprime_factor_bounds`, `factorHamiltonian_eq_diagonal`, `factorHamiltonian_isHermitian`, `factorHamiltonian_posSemidef`, `factorHamiltonian_mulVec_ket`, `qite_factorHamiltonian_tendsto_solutions` |
| §4 Eqs. (11)–(17) (`main.tex:141–180`) | Worked `N = 15 = 5 × 3` binary & spin Hamiltonians (Eqs. (14)–(15)), unique ground state `|110⟩` (Eq. (16)), spectral gap `36`, `> 90%` probability at `T = 1`, and `τ → ∞` convergence | `h15_binary_expansion`, `h15_spin_literal_counterexample`, `h15_spin_repaired_eq`, `h15_quantumSpinPoly_eq_factorHamiltonian`, `h15_unique_ground_state`, `h15_qite_prob_at_one_gt_ninety_percent`, `h15_qite_tendsto_ket_sol15` |
| §5 Eqs. (18)–(19) & §7 (`main.tex:188–208, 339`) | `R_y`+CNOT ansatz maintains real amplitudes, `F = 4 M`, `∑ F_{ij} θ̇_j = -2 ∂_i ⟨H⟩`, energy descent, Euler equivalence, and uniform-superposition initialization | `isRealAmplitude_ansatzState`, `qfiMatrix_eq_four_smul_mclachlanMatrix`, `qfiMatrix_ne_four_smul_mclachlanMatrix_complex_counterexample`, `mclachlanRHS_eq_neg_half_deriv_expectation`, `mclachlan_iff_qfi_gradient`, `qfi_gradient_energy_descent`, `eulerUpdate_qfi_eq_mclachlan`, `ansatzState_uniform_init`, `ansatzState_mclachlan_iff_qfi_gradient` |
| Abstract, §§1 & 3, App. B Eq. (26) (`main.tex:52, 65, 135, 406–414`) | Five-family monomial expansion, exact count `[n(n + 1)/2]² + 1 = O(n⁴)`, and `O(n⁵ d)` per-iteration circuit complexity when `d = O(n³)` | `binary_factor_cost_expansion`, `hamiltonianTermCount_eq_five_families`, `hamiltonianTermCount_isBigO`, `circuitsForC_isBigO`, `circuitsForM_isBigO`, `circuitsPerIteration_explicit_bound`, `circuitsPerIteration_isBigO`, `circuitsPerIterationSpin_isBigO` |
| Joint non-vacuity witness | Unconditional non-degenerate joint instantiation on the 3-qubit `N = 15` instance with a 1-layer entangling `R_y`+CNOT circuit | `nonvacuity_qite_and_variational_qfi_for_15` |

## Formalization Notes

During formalization of `arXiv:2107.10196`, two small algebraic/sign discrepancies in displayed
equations of the compiled LaTeX source (`main.tex`) were identified,
verified with compiling counterexamples under standard Lean axioms, and repaired so that all
downstream statements hold faithfully:

1. **Duplicate spin-product subscript in Section 4 Eq. (15) (`main.tex:166`, `arXiv:2107.10196`)**:
   The printed spin Hamiltonian for `N = 15` reads
   `H(s_0, s_1, s_2) = 90 - 36 s_2 - 40 s_1 - 20 s_0 + 2 s_2 s_0 + 4 s_2 s_0 + 20 s_0 s_1 + 16 s_0 s_1 s_2`,
   duplicating the `s_2 s_0` term while omitting `s_2 s_1`. Substituting `x_i = (s_i + 1)/2` into
   Eq. (14) (`main.tex:161`) produces `+ 4 s_2 s_1` in place of `+ 4 s_2 s_0`. The theorem
   `Papers.arxiv_2107_10196.h15_spin_literal_counterexample` verifies that at the solution
   assignment `(s_0, s_1, s_2) = (-1, 1, 1)` (`x_0 = 0, x_1 = 1, x_2 = 1`), the literal printed
   formula evaluates to `-8 ≠ 0 = H(0, 1, 1)`. Replacing `+ 4 s_2 s_0` by `+ 4 s_2 s_1` yields exact
   equality for all `s_i ∈ {-1, 1}` (`Papers.arxiv_2107_10196.h15_spin_repaired_eq`) and matches
   the Pauli-spin operator `factorHamiltonian 15 2 1` identically
   (`Papers.arxiv_2107_10196.h15_quantumSpinPoly_eq_factorHamiltonian`).
2. **Omitted leading minus sign in inline definitions of `C_i` (Section 5 Eq. (19), `main.tex:206`,
   and Appendix A, `main.tex:401`, `arXiv:2107.10196`)**:
   Section 2 Eq. (6) (`main.tex:99`), Appendix A Eq. (25) (`main.tex:399`), and Section 5's QFI–
   gradient equation `∑_j F_{ij} θ̇_j = -2 ∂_i ⟨H⟩_ψ` (`main.tex:208`) all use the signed
   right-hand side `C_i = -Re⟨ψ | H | ψ_i⟩ = -(1/2) ∂_i ⟨H⟩_ψ`. In contrast, the inline summaries at
   `main.tex:206` and `main.tex:401` print `C_i = Re⟨ψ | H | ψ_i⟩` without the minus sign. The
   theorem `Papers.arxiv_2107_10196.mclachlan_unsigned_rhs_counterexample` verifies on a 1-qubit
   normalized real-amplitude system (`H = Z`, `|ψ(θ)⟩ = R_y(θ)|0⟩` at `θ = π/2`) that solving
   `M v = C⁺` with the unsigned right-hand side yields McLachlan objective value `4 > 0` (failing to
   minimize the variational distance), whereas `mclachlanRHS` with the minus sign yields the unique
   global minimizer with objective value `0` and agrees with `∑_j F_{ij} θ̇_j = -2 ∂_i ⟨H⟩_ψ`
   (`Papers.arxiv_2107_10196.mclachlan_iff_qfi_gradient`).

## Source & Attribution

- **Title**: *Prime Factorization Using Quantum Variational Imaginary Time Evolution*
- **Author(s)**: Raja Selvarajan, Vivek Dixit, Xingshan Cui, Travis S. Humble, Sabre Kais
- **Copyright**: Copyright © 2021 Raja Selvarajan, Vivek Dixit, Xingshan Cui, Travis S. Humble, Sabre Kais (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.10196 (`arXiv:2107.10196v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
