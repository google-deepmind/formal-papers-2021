# Many-Qudit Representation for the Travelling Salesman Problem Optimisation

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical constructions, equivalence theorems, complexity and
Hilbert-space scaling bounds, symmetry and variational identities, and compiled statement analyses
for *Many-Qudit representation for the Travelling Salesman Problem Optimisation* (`arXiv:2102.13298`)
by Vladimir Vargas-Calderón, Nicolas Parra-A., Herbert Vinck-Posada, and Fabio A. González, verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

While all tour-length, QUBO/Ising (with penalty weight), diagonal many-qudit, Hilbert-space
dimension, coupling-graph sparsity, binary-encoding, linear-TSP optimality, Stirling, variational
Monte Carlo, Metropolis–Hastings, translational-symmetry, and RBM/CNN neural-quantum-state results
hold and are proved in full, the unconstrained ground-state claims for the literal off-diagonal
clause of Eq. (2) (`70060.tex:132`) and for the two-qudit nearest-neighbour ring Hamiltonian
Eq. (3)–(4) (`70060.tex:136–143`) do not hold as literally stated over the full many-qudit Hilbert
space; these are formally disproved on standard Lean axioms alongside exact valid-tour basis
identities, a nearest-neighbour 1D ring no-go theorem, and verified diagonal and pairwise two-qudit
repairs (see [Formalization Notes](#formalization-notes)). Empirical VMC+NQS hyperparameter sweeps
and runtime curves (Section IV, Figures 2–3, and Appendix C Optuna/Adam settings) are numerical
benchmarks outside mathematical theorem scope.

## Source & Attribution

- **Title**: *Many-Qudit representation for the Travelling Salesman Problem Optimisation*
- **Author(s)**: Vladimir Vargas-Calderón, Nicolas Parra-A., Herbert Vinck-Posada, Fabio A. González
- **Copyright**: Copyright © 2021 Vladimir Vargas-Calderón, Nicolas Parra-A., Herbert Vinck-Posada, Fabio A. González (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.13298 (`arXiv:2102.13298v3`); DOI: https://doi.org/10.7566/JPSJ.90.114002; J. Phys. Soc. Jpn. 90, 114002 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

Reusable textbook quadratic unconstrained binary optimization (QUBO), Ising energy-form translation,
exact penalty theory, two-way one-hot permutation-matrix penalties (with sharp infeasible gap `2`),
and diagonal quantum optimization Hamiltonian spectral theorems live in
`PaperLib/Optimization/IntegerProgramming/QUBO.lean` (`namespace PaperLib.Optimization`). Paper
modules live in `namespace Papers.arxiv_2102_13298` and are re-exported by
`Papers/arxiv_2102_13298.lean`:

- **`Papers/arxiv_2102_13298/Defs.lean`** — Cyclic tour length `tourLength`, valid tours
  `IsValidTour` (`card_validTours = N!`), optimal tour length `optTourLength` and `IsOptimalTour`;
  cyclic and dihedral tour quotients `DirectedRoute` (`card_directedRoute = (N - 1)!`) and
  `UnorientedRoute` (`card_unorientedRoute = (N - 1)! / 2` for `N ≥ 3`, `70060.tex:76`);
  NP-completeness recall (`tsp_npComplete`, `tsp_npHard`, `symTSP_npComplete`) and exact decision
  equivalence `toTSPInstance_mem_TSP_iff` with `Cslib.Complexity.TSP` (`70060.tex:67, 76`);
  `N²`-qubit vs. `N`-qudit Hilbert spaces `QubitTSPSpace` (`2^{N²}`, isometric to
  `Cslib.Quantum.Qubits (N^2)`) and `QuditTSPSpace` (`N^N = 2^{N log₂ N}`), strict reduction
  `finrank_quditTSPSpace_lt_finrank_qubitTSPSpace`, ratio decay `tendsto_qudit_div_qubit_dim`, and
  Stirling asymptotics `tendsto_stirling_ratio`, `tendsto_validTour_fraction_zero`, and
  `tendsto_validTour_fraction_root` (`70060.tex:67, 80, 102, 117, 190, 194`); linear-layout TSP
  `linearDist N` with exact optimal tour length `2(N - 1)` (`optTourLength_linearDist`), optimality
  of `(1, 2, …, N)` (`isOptimalTour_linearDist_refl`), and four-city degeneracy
  (`linearDist_fin4_degeneracy`, `70060.tex:119, 165, 169, 266`).
- **`Papers/arxiv_2102_13298/QUBO.lean`** — Section II TSP QUBO `tspQUBO` / `tspQUBOUnscaled`
  (Eq. 1, `70060.tex:94–100`) and `N²`-qubit Ising form/Hamiltonian `tspIsing` /
  `tspIsingHamiltonian` (`70060.tex:102`); exact minimization and quantum ground-state equivalence
  (`tspQUBO_minimizer_iff_isOptimalTour`, `minEigenval_tspIsingHamiltonian`,
  `tspIsingHamiltonian_groundState_iff`, `minEigenval_tspIsingHamiltonian_signed`); unit-penalty
  threshold witness `tspQUBOUnscaled_lt_optTourLength_linearDist`; exact per-qubit coupling degree
  `4(N - 1)` (`degree_tspIsing_couplingGraph`), total undirected coupling count `2 N² (N - 1)`
  (`card_edgeFinset_tspIsing_couplingGraph`, `70060.tex:104`), and joint witness
  `linearDist_tspIsing_nonvacuity`.
- **`Papers/arxiv_2102_13298/ManyQudit.lean`** — Section III global Eq. (2) many-qudit Hamiltonians
  `diagQuditHamiltonian` (exact quantum ground energy and ground-state characterization in
  `minEigenval_diagQuditHamiltonian` and `diagQuditHamiltonian_groundState_iff`) and
  `literalQuditHamiltonian` (computational-basis minimization alongside superposition refutations);
  literal two-qudit operator `twoBodyOp` (Eq. 3, `70060.tex:136`), cylinder embedding
  `twoQuditCylinder` bridged to `TauCeti.QuantumSpin.inclusion`
  (`twoQuditCylinder_eq_tauCeti_inclusion`), and 1D periodic ring Hamiltonian `ringQuditHamiltonian`
  (Eq. 4, `70060.tex:141`) with Hermiticity, exact valid-tour expectation values
  (`ringQuditHamiltonian_validTour_ket_eq`, `ringQuditHamiltonian_validTour_minimizer_iff`),
  `N`-edge / degree-`2` ring graph `ringCouplingGraph` (`degree_ringCouplingGraph`,
  `card_edgeFinset_ringCouplingGraph`, `ring_sparsity_lt_qubo`, `70060.tex:145`), full-space
  refutation and nearest-neighbour no-go theorems, and repaired `pairwiseQuditHamiltonian`
  (`minEigenval_pairwiseQuditHamiltonian`, `pairwiseQuditHamiltonian_groundState_iff`,
  `card_pairwiseQuditCouplings`); binary HOBO encoding into `2^b · b` qubits preserving dimension
  and spectrum (`binaryQuditSpaceEquiv`, `finrank_binaryEncodedQubits`,
  `minEigenval_binaryEncodeHamiltonian`, `70060.tex:147`); and joint witness
  `manyQudit_fin4_nonvacuity`.
- **`Papers/arxiv_2102_13298/VariationalNQS.lean`** — Appendix A variational Monte Carlo expectation
  `vmcExpectation`, Rayleigh lower bound `minEigenval_le_re_vmcExpectation`, Born probabilities
  `bornProb` (bridged to `Cslib.Quantum.measureProb`), exact local-energy factorization
  `vmcExpectation_eq_sum_bornProb_localEnergy` (Eq. (A2), `70060.tex:218`), sample-truncation error
  bound `norm_vmcExpectation_sub_vmcSampleApprox_le` and exactness
  `vmcSampleApprox_eq_of_sum_bornProb_eq_one` (Eq. (A3), `70060.tex:222`), and Metropolis–Hastings
  detailed balance `mhTransition_detailedBalance`, stationarity `mhTransition_stationary`, and
  valid-tour swap invariance `isValidTour_swapSites` (`70060.tex:231, 272, 279`); Appendix B unitary
  cyclic translation `quditShiftOp` / `shiftPermMatrix` commuting with all four many-qudit
  Hamiltonians, simultaneous Bloch eigenstates `quditShiftOp_blochTourState`, shift- and energy-
  preserving one-hot bijection `validQuditEquivValidQubit_shift_and_energy` (`70060.tex:248`), RBM
  hidden-spin marginalization `rbm_psi_eq_sum_hidden` (`70060.tex:253`), periodic CNN quantum
  translational invariance `quditShiftOp_cnn_wavefunction` (`70060.tex:257–260`), and concrete
  ReLU-CNN witness `relu_cnn_fin4_nonvacuity`.

## Formalization Notes

1. **Two-qudit operator Eq. (3) and nearest-neighbour ring Hamiltonian Eq. (4)**
   (`70060.tex:136–143`, `arXiv:2102.13298`): In
   `⟨i, j | D̂ | ℓ, m⟩ = d_{i,j} δ_{i,ℓ} δ_{j,m} + p'(2 - δ_{i,ℓ} - δ_{j,m})`, setting `(ℓ, m) =
   (i, j)` yields `2 - δ_{i,i} - δ_{j,j} = 0` for all `(i, j)` including `i = j`. Consequently, on
   every computational basis state `|n⟩`, `⟨n | Ĥ | n⟩ = ∑_k d_{n_k, n_{k+1}}` with no penalty for
   repeated city occupations (`Papers.arxiv_2102_13298.ringQuditHamiltonian_diag`), so when
   `d_{i₀,i₀} = 0` and `0 < optTourLength d` (`N ≥ 2`, e.g. `linearDist N`), the constant invalid
   state `|i₀, …, i₀⟩` achieves energy `0 < optTourLength d` for every `p' ∈ ℝ`
   (`Papers.arxiv_2102_13298.ringQuditHamiltonian_const_ket_lt_optTourLength`,
   `Papers.arxiv_2102_13298.ringQuditHamiltonian_linearDist_groundEnergy_ne_optTourLength`).
   Moreover, for every distance matrix `d` and large `p' > 0`, the off-diagonal coupling `2 p'`
   gives the antisymmetric two-tour superposition `|π₀⟩ - |π₁⟩` (for an adjacent transposition) a
   Rayleigh quotient strictly below `optTourLength d`, diverging to `-∞` as `p' → +∞`
   (`Papers.arxiv_2102_13298.ringQuditHamiltonian_minEigenval_lt_optTourLength`). More generally,
   a strictly nearest-neighbour 1D periodic ring cannot rule out non-adjacent city repetitions such
   as `(1, 2, 1, 2)` and `(3, 4, 3, 4)`: on the 4-city linear TSP, no Hermitian two-qudit operator
   whose ring Hamiltonian agrees with the tour length on valid permutations achieves ground energy
   `6` (`Papers.arxiv_2102_13298.no_nearestNeighbor_ring_solves_linearTSP_fin4`). On the valid-
   tour basis states `{|π⟩ : π ∈ S_N}` sampled in the authors' numerical experiments
   (`70060.tex:279`), Eq. (4) evaluates exactly to `tourLength d π` and is minimized precisely by
   optimal TSP tours (`Papers.arxiv_2102_13298.ringQuditHamiltonian_validTour_minimizer_iff`); on
   the full Hilbert space, adding diagonal pairwise collision projectors `p' δ_{n_k, n_ℓ}` across
   all `N(N - 1)/2` qudit pairs recovers exact TSP ground states for `optTourLength d + N M < p'`
   (`Papers.arxiv_2102_13298.minEigenval_pairwiseQuditHamiltonian`,
   `Papers.arxiv_2102_13298.pairwiseQuditHamiltonian_groundState_iff`).
2. **Off-diagonal clause for the global many-qudit Hamiltonian Eq. (2)** (`70060.tex:124–132`,
   `arXiv:2102.13298`): Following Eq. (2), `70060.tex:132` specifies `⟨n | Ĥ | n'⟩ = p` for
   `n ≠ n'`. While minimizing over computational basis states `{|n⟩}` still selects optimal TSP
   tours for `optTourLength d < p`
   (`Papers.arxiv_2102_13298.literalQuditHamiltonian_ket_minimizer_iff`), over quantum
   superpositions (`N ≥ 2`) every difference `|0,…,0⟩ - |1,…,1⟩` of invalid basis states is an exact
   `0`-eigenvector (`Papers.arxiv_2102_13298.literalQuditHamiltonian_invalid_zero_eigenvector`)
   and antisymmetric two-tour superpositions achieve energy strictly below `optTourLength d` for
   large `p` (`Papers.arxiv_2102_13298.literalQuditHamiltonian_minEigenval_lt_optTourLength`).
   Setting the off-diagonal matrix elements to `0` (`Papers.arxiv_2102_13298.diagQuditHamiltonian`)
   repairs Eq. (2) sharply, giving exact ground energy `optTourLength d` and ground-state support
   exclusively on optimal TSP tours for all `p > optTourLength d`
   (`Papers.arxiv_2102_13298.minEigenval_diagQuditHamiltonian`,
   `Papers.arxiv_2102_13298.diagQuditHamiltonian_groundState_iff`).
3. **Penalty multiplier threshold in the QUBO objective Eq. (1)** (`70060.tex:94–100`,
   `arXiv:2102.13298`): Display Eq. (1) writes unit weight on the row and column one-hot squared
   penalties and notes immediately afterward (`70060.tex:100`) that penalty coefficients are
   customarily multiplied into the last two terms. For every `N ≥ 3` on the linear-layout TSP,
   unit penalty `lam = 1` gives the invalid configuration `partialChainMatrix N` objective value
   `N < 2(N - 1) = optTourLength (linearDist N)`
   (`Papers.arxiv_2102_13298.tspQUBOUnscaled_lt_optTourLength_linearDist`), whereas scaling the
   penalty terms by any `lam` with `optTourLength d < 2 lam` (for `d_{i,j} ≥ 0`, using the sharp
   infeasible assignment gap `2`, or `optTourLength d + N³ M < 2 lam` when `d_{i,j} ≥ -M`) yields
   exact global equivalence between TSP, QUBO, and the `N²`-qubit Ising ground state
   (`Papers.arxiv_2102_13298.minEigenval_tspIsingHamiltonian`,
   `Papers.arxiv_2102_13298.minEigenval_tspIsingHamiltonian_signed`).
4. **Minor notation clarifications**: In Appendix C (`70060.tex:266`), the prose writes `x_i = N`
   for the linear-layout city coordinates introduced as `x_n = n` in Section IV (`70060.tex:169`);
   `linearCoord` uses `x_n = n`, matching the optimal length `2(N - 1)` and Footnote 6. In
   Appendix B (`70060.tex:248`), the cyclic shift acts on individual tour kets by permuting basis
   states (`quditShiftOp_ket`) and admits phase eigenvalues `e^{i d}` on translational Bloch
   superpositions (`quditShiftOp_blochTourState`), with `d = 0` realized identically by every
   periodic CNN state (`quditShiftOp_cnn_wavefunction`).
