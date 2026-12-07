# Optimizing Ansatz Design in QAOA for Max-cut (`arXiv:2106.02812`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Ritajit Majumdar, Dhiraj Madan, Debasmita Bhoumik, Dhinakaran Vinayagamurthy, Shesha S. Raghunathan, and Susmita Sur-Kolay, *Optimizing Ansatz Design in QAOA for Max-cut* (`arXiv:2106.02812`).

## Source & Attribution

- **Title**: *Optimizing Ansatz Design in QAOA for Max-cut*
- **Author(s)**: Ritajit Majumdar, Dhiraj Madan, Debasmita Bhoumik, Dhinakaran Vinayagamurthy, Shesha S. Raghunathan, Susmita Sur-Kolay
- **Copyright**: Copyright © 2021 Ritajit Majumdar, Dhiraj Madan, Debasmita Bhoumik, Dhinakaran Vinayagamurthy, Shesha S. Raghunathan, Susmita Sur-Kolay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.02812v4 (`arXiv:2106.02812v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, circuit identities, graph-theoretic constructions, optimality theorems, and analytical noise-model derivations in Sections 1–5 (and Eq. (16) of Section 6) of `arXiv:2106.02812` under standard Lean axioms, with zero `sorry`. Section 6's empirical Qiskit transpilation benchmarks and `ibmq_manhattan` noisy simulation plots (Table 2, Fig. 5) are experimental measurements rather than formal mathematical theorems and are not formalized.

All declarations live in `namespace Papers.arxiv_2106_02812` and build directly on existing canonical libraries:
- `CslibFrontier.Computability.Circuit.Quantum.Basic` and `PhaseGates` (`Cslib.Quantum.Qubits`, `Gate`, `PlacedGate`, `Circuit`, `Gate.cnot`, `Gate.hadamard`, `Gate.pauliZ`)
- `TauCeti.Combinatorics.SimpleGraph.Coloring.Edge`, `TauCeti.Combinatorics.Graph.LineGraph`, and `TauCeti.Combinatorics.Graph.Matching.Coloring` (`SimpleGraph.EdgeColoring`, `SimpleGraph.chromaticIndex`)
- `PaperLib.Combinatorics.SimpleGraph.LocalMultigraphVizing` (`Graph.nonempty_edgeColoring_of_hub_bound`, from which Vizing's theorem is proved unconditionally)
- `PaperLib.Combinatorics.SimpleGraph.DFSTree` (`SimpleGraph.DFSTrace`, `SimpleGraph.IsDFSTreeAt`, `SimpleGraph.Connected.exists_isDFSTreeAt`)

## Module Structure

- `Papers/arxiv_2106_02812/QuantumAnsatz.lean`: single-qubit phase/rotation gates (`phaseGate`, `rzGate`, `rxGate`), placed register gates, disjoint-wire commutativity, uniform and phase superpositions, Max-Cut problem and mixer Hamiltonians (Eq. (2)), cost-unitary factorization, depth-`p` QAOA ansatz (Eq. (1)), and pure-state fidelity (Eq. (16)).
- `Papers/arxiv_2106_02812/Equivalence.lean`: edge circuits `U₁`/`U₂`, exact realization and control/target symmetry, Theorem 1 (`thm:equiv`) with reversed-order counterexamples, edge schedules, CNOT counts, and Corollary 1.1 (`cor:cond`).
- `Papers/arxiv_2106_02812/EdgeColoring.lean`: unconditional Vizing's theorem, matching-partition equivalence, parallel commutativity of same-color edge circuits, Algorithm 1 (`alg:edgecol`), Lemma 2, Eq. (10) bounds, and the `K₄` worst-case example.
- `Papers/arxiv_2106_02812/DFSOptimization.lean`: Algorithm 2 (`alg:dfs`), Theorem 3 (`thm:dfs`), Theorem 4 (`thm:optimal`) under Corollary 1.1 and prefix invariance, global fidelity-`1` counterexamples on `K₃` and for all `n ≥ 3`, and the `C₄` comparison.
- `Papers/arxiv_2106_02812/ErrorTradeoff.lean`: noise model (Eqs. (11)–(13)), comparative statics of `λ` (Section 5.1.1), spanning-tree residual degree and edge-colorability, depth–CNOT trade-off (Eqs. (14)–(15)), Table 1 device threshold verification, and joint non-vacuity witness on `C₄`.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2106_02812` |
| :--- | :--- |
| Eq. (1)–(2), `H_P`, `H_M`, `\|ψ₀⟩`, factorization (`L74–171`) | `problemHamiltonian`, `mixerHamiltonian`, `uniformState`, `hadamardLayer_eval_ket_zero`, `unweightedCostUnitary_eq_list_prod`, `qaoaAnsatz`, `edgeCircuitU1_phase_matrix_eq`, `edgeCircuitU1_phase_symm`, `traditional_qaoa_cnot_count` |
| Theorem 1 (`thm:equiv`, `L200–256`) | `theorem_equiv_general`, `theorem_equiv_phase`, `theorem_equiv_rz`, `theorem_equiv_literal_order_counterexample`, `theorem_equiv_literal_order_counterexample_rz` |
| Corollary 1.1 (`cor:cond`, `L258–274`) | `IsCorCondValid`, `corollary_cond_schedule_eval`, `corollary_cond_qaoa_p1_fidelity_one`, `corollary_cond_fresh_either_orientation`, `corollary_cond_visited_must_be_control` |
| Vizing bounds & parallel layers (`L285–295`) | `simpleGraph_vizing_bounds`, `simpleGraph_edgeColorable_maxDegree_add_one`, `edgeColorable_iff_exists_matching_partition`, `same_color_edgeCircuitU1_comm`, `same_color_edgeCircuitU2_comm` |
| Algorithm 1 & Lemma 2 (`alg:edgecol`, `L297–322`) | `maxColorClass`, `edgeColoringSchedule`, `lemma_first_layer_isCorCondValid`, `algorithm1_edgeColoring_correct`, `k4_no_second_layer_optimization` |
| Eq. (10) (`eq:edge_col`, `L326–333`) | `edge_coloring_lower_bound`, `edge_coloring_upper_bound`, `edge_coloring_vizing_bounds` |
| Algorithm 2 & Theorem 3 (`alg:dfs`, `thm:dfs`, `L343–371`) | `exists_dfs_discovery_edges_of_dfsTrace`, `theorem_dfs_tree_edges_optimizable`, `theorem_dfs_optimization` |
| Theorem 4 (`thm:optimal`, `L392–399`) & `C₄` (`L423`) | `theorem_optimal_corCond_acyclic`, `theorem_optimal_corCond_le`, `isCorCondValid_of_prefix_invariant`, `theorem_optimal_prefix_invariant`, `theorem_optimal_global_counterexample_K3`, `theorem_optimal_global_counterexample_K3_rz`, `theorem_optimal_global_counterexample_forall_ge_three`, `c4_edgeColoring_vs_dfs` |
| Eqs. (11)–(13) & Sec. 5.1.1 (`L430–483`) | `pSuccess`, `pSuccessOpt`, `deviceLambda`, `pSuccessOpt_eq_pSuccess_mul_ratio`, `pSuccessOpt_ge_pSuccess_iff`, `deviceLambda_strictMono_T1`, `deviceLambda_strictAnti_tcx`, `deviceLambda_strictMono_pcx` |
| Sec. 5.2, Eqs. (14)–(15), Table 1 (`L485–528`) | `maxDegree_sdiff_spanningTree_le`, `edgeColorable_sdiff_spanningTree`, `dfs_depth_bound_increase`, `dfs_useful_lambda_iff`, `lambda_threshold_lt_one`, `lambda_threshold_tendsto_one`, `dfs_useful_of_one_le_lambda`, `ibm_devices_satisfy_dfs_threshold`, `joint_nonvacuity_witness_c4` |
| Eq. (16) fidelity (`eq:graph_succ`, `L649`) | `stateFidelity`, `stateFidelity_nonneg`, `stateFidelity_le_mul_norm_sq`, `stateFidelity_self_of_norm_eq_one` |

## Formalization Notes

1. **Operator-product order and single-qubit gate convention in Theorem 1 (`thm:equiv`, `main.tex:200–256`, `arXiv:2106.02812v4`)**:
   - The prose of Section 3 (`main.tex:196`) and the proof of Theorem 1 (`main.tex:232`) delete the *first* (rightmost) applied CNOT gate, yielding the operator `U₂ = CNOT_{jk} (I_j ⊗ R_z(2γ_l)_k)` (circuit order `[R_z, CNOT]`). By contrast, the statement line `main.tex:206` prints `U₂ = (I_j ⊗ R_z(2γ_l)_k) CNOT_{jk}` (which deletes the *second* applied CNOT under standard right-to-left operator composition). Under standard right-to-left composition, `U₁ |ψ⟩ = U₂ |ψ⟩` holds for `CNOT_{jk} (I_j ⊗ D_k)` (`theorem_equiv_general`, `theorem_equiv_phase`, `theorem_equiv_rz`), whereas deleting the second CNOT fails even on `n = 2`, `S = ∅` (`theorem_equiv_literal_order_counterexample`, `theorem_equiv_literal_order_counterexample_rz`).
   - In Eqs. (4)–(8) (`main.tex:223, 235`), the gate denoted `R_z(2γ_l)` acts on computational basis states by `|x_k⟩ ↦ e^{-i γ_l x_k} |x_k⟩`, i.e., the phase gate `phaseGate (-γ_l) = diag(1, e^{-i γ_l}) = exp(-i γ_l (I - Z)/2)`, which realizes `exp(-i γ_l (I - Z_j Z_k)/2)` without any global phase (`edgeCircuitU1_phase_matrix_eq`). The standard Pauli-`Z` rotation `rzGate (-γ_l) = exp(i (γ_l/2) Z)` realizes the same edge operator up to the global phase `e^{i γ_l / 2}` (`edgeCircuitU1_rz_matrix_eq_smul`). Theorem 1 (`theorem_equiv_general`) holds for every single-qubit gate `D`.

2. **Scope of the `n - 1` optimality bound in Theorem 4 (`thm:optimal`, `main.tex:392–399`) and Contribution (ii) (`main.tex:108`, `arXiv:2106.02812v4`)**:
   - The proof in `main.tex:398` applies Corollary 1.1 (`cor:cond`) to a cycle edge to conclude that at most `n - 1` edges can be optimized. We formalize this argument cleanly in two sharp forms: (a) under Corollary 1.1 (`IsCorCondValid`), the optimized edges form an acyclic subgraph (by considering the last edge of any cycle in execution order) and number at most `n - 1` (`theorem_optimal_corCond_acyclic`, `theorem_optimal_corCond_le`); and (b) Corollary 1.1 is both necessary and sufficient for step-by-step (prefix-wise) preservation of the partial QAOA state for all `γ ∈ ℝ` (`isCorCondValid_of_prefix_invariant`, `theorem_optimal_prefix_invariant`).
   - If one relaxes the requirement to *global* final-state fidelity `1` with the `p = 1` Max-Cut QAOA ansatz (as stated without the Corollary 1.1 restriction in `main.tex:108` and `main.tex:393`), intermediate CNOT scrambling can cancel at the end of the circuit, allowing strictly more than `n - 1` first-CNOT deletions. On the connected complete graph `K₃` (`n = 3`, `m = 3`), deleting the first CNOT on all `3 > 2 = n - 1` edges in order `(1,2), (0,2), (0,1)` yields exact vector equality (fidelity `1`) with the `p = 1` Max-Cut QAOA ansatz for all `γ, β ∈ ℝ` under both phase-gate and standard `R_z` conventions (`theorem_optimal_global_counterexample_K3`, `theorem_optimal_global_counterexample_K3_rz`). Attaching a path of length `n - 3` gives a connected simple graph on `n` vertices admitting `n > n - 1` exact first-CNOT deletions for every `n ≥ 3` (`theorem_optimal_global_counterexample_forall_ge_three`).

3. **Depth-layer accounting in Section 5.2 (`main.tex:487–504`, `arXiv:2106.02812v4`)**:
   - Eq. (14) (`(n - 1) + Δ - (Δ + 1) = n - 2`) compares the worst-case edge-operator layer bound `(n - 1) + Δ` of the DFS circuit against the Vizing edge-coloring bound `Δ + 1` (and gives the same difference `n - 2` when comparing DFS CNOT layers `(n - 1) + 2Δ` against edge-coloring-optimized CNOT layers `1 + 2Δ`). Comparing DFS CNOT layers against traditional Vizing-colored CNOT layers `2(Δ + 1)` yields `n - 3`, while comparing against a Class-1 coloring with `2Δ` CNOT layers yields `n - 1`. All four comparisons are recorded in `dfs_depth_bound_increase`, and `dfs_useful_of_one_le_lambda` establishes that `λ ≥ 1` suffices for every `N₁ ≤ n - 1` (hence for both `n - 2` and `n - 1`).

4. **Manuscript revision divergence from `arXiv:2106.02812v4` (`main.tex:80–88`, `485–527`)**:
   - **Problem Hamiltonian sign (`Eq. (2)`, `eq:max_cut`, `main.tex:80–88`)**: `arXiv:2106.02812v4` initially printed `H_P = -(1/2) ∑_{(j,k) ∈ E} w_{jk} (I - Z_j Z_k)`, whereas the authors' updated manuscript revision (`main.tex:84–88`, marked `%updated`) adopts the positive sign `H_P = +(1/2) ∑_{(j,k) ∈ E} w_{jk} (I - Z_j Z_k)` (retaining the earlier `-(1/2)` form commented out at `main.tex:80–83`). `QuantumAnsatz.lean` (`edgeHamiltonian`, `problemHamiltonian`) formalizes the updated `+(1/2)` convention; the two conventions are mathematically equivalent up to parameter negation `γ ↦ -γ` (since `γ ∈ ℝ` is universally quantified throughout).
   - **Section 5.2 depth-bound and threshold equations (`eq:cond2`, `eq:condition`, `main.tex:485–527`)**: `arXiv:2106.02812v4` originally printed ceiling-based depth formulas `n - 1 + ⌈(m - n + 1)/Δ⌉ - ⌈m/(Δ + 1)⌉` (`eq:cond2`) and `n ≥ 1 + m/((Δ + 1)(Δ(λ - 1) + 1))` (`eq:condition`), which are mathematically erroneous (for example, deleting a spanning tree from `K₄` leaves `m - n + 1 = 3` edges forming a triangle `K₃` that requires `3` layers rather than `⌈3/3⌉ = 1`, and for `λ < 1 - 1/Δ` the denominator `Δ(λ - 1) + 1` becomes negative so the threshold inequality holds vacuously even when `pSuccessOpt < pSuccess`). The authors' updated revision (`main.tex:485–527`) replaces those formulas with the Vizing-layer depth difference `(n - 1) + Δ - (Δ + 1) = n - 2` (Eq. (14), `eq:cond2`) and threshold `(n - 2)/(n - 1) ≤ λ` (Eq. (15), `eq:condition`), which `ErrorTradeoff.lean` (`dfs_depth_bound_increase`, `dfs_useful_lambda_iff`, `lambda_threshold_lt_one`, `lambda_threshold_tendsto_one`, `dfs_useful_of_one_le_lambda`, `ibm_devices_satisfy_dfs_threshold`) faithfully formalizes alongside the unconditional residual Vizing bound `χ'(G \ T) ≤ Δ(G)` (`maxDegree_sdiff_spanningTree_le`, `edgeColorable_sdiff_spanningTree`).
