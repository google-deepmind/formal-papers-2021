# Depth Optimized Ansatz Circuit in QAOA for Max-Cut (`arXiv:2110.04637`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, circuit-equivalence proofs, graph-theoretic depth separations, cost function, and greedy rooted spanning-tree algorithm from *Depth Optimized Ansatz Circuit in QAOA for Max-Cut* (`arXiv:2110.04637`).

## Source & Attribution

- **Title**: *Depth Optimized Ansatz Circuit in QAOA for Max-Cut*
- **Author(s)**: Ritajit Majumdar, Debasmita Bhoumik, Dhiraj Madan, Dhinakaran Vinayagamurthy, Shesha Raghunathan, Susmita Sur-Kolay
- **Copyright**: Copyright © 2021 Ritajit Majumdar, Debasmita Bhoumik, Dhiraj Madan, Dhinakaran Vinayagamurthy, Shesha Raghunathan, Susmita Sur-Kolay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.04637 (`arXiv:2110.04637v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, circuit identities, combinatorial bounds, counterexamples, and algorithmic theorems in Sections 1–4 of `arXiv:2110.04637` (`main.tex`) under the paper's standing assumptions (`main.tex:158`: connected, undirected, unweighted finite simple graphs `G = (V, E)` with `|V| = n` and `|E| = m`):

- **Section 2 (QAOA for Max-Cut & Rooted-Tree CNOT Reduction)**: Exact `n`-qubit quantum circuit model on `Cslib.Quantum.Qubits`, Eqs. (1)–(2), Fig. 1, exact functional equivalence of removing the first CNOT on all `n - 1` tree edges at `p = 1` under Conditions (i)–(ii) (`main.tex:179-185, 206`), non-equivalence at `p > 1` (`main.tex:184`), and the `2`-regular cycle `C_n` depth separation (`main.tex:187`).
- **Section 3 (Tree Depth, Delayed Start, Problem 1 & Conjecture)**: Branching factor and level identities (`main.tex:266-271`), delayed-start lower bounds (`main.tex:274`), height-vs-depth counterexample trees (Figs. 4 and 6, `main.tex:213-260`), Problem 1 (`main.tex:289-296`), and the Section 3.1 NP-completeness conjecture stated as an explicit `Prop` definition (`main.tex:279-300`).
- **Section 4 (Cost Function, Algorithm 1 & Lemma 2)**: Cost function Eq. (3) and its sign/monotonicity properties (`main.tex:319-334`), executable Algorithm 1 (`main.tex:336-369`), Lemma 2 spanning-tree correctness, Problem 1 and Section 2.2 compliance, exact frontier and total work bounds (`≤ Δ · n²`), asymptotic `O(Δ · n²)` / `O(n²)` / `O(n³)` complexity bounds (`main.tex:371-393`), end-to-end QAOA ansatz equivalence, and concrete non-degenerate joint witnesses on `C_6` and `K_4`.
- **Section 5 (Empirical Simulations)**: Section 5 (`main.tex:474-573`) reports empirical Qiskit simulations on Erdős–Rényi and complete graphs under the `ibmq_manhattan` noise model rather than mathematical theorems; we formalize the success-probability observable `successProb = |⟨ψ | ψ_e⟩|²` (`main.tex:539`), while empirical plots and numerical tables are outside the scope of formal proof.

All theorems are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Conditional Hypotheses

- **Explicit open-conjecture definitions (not kernel axioms):** `Papers.arxiv_2110_04637.Problem1NPCompleteConjecture` (`Papers/arxiv_2110_04637/TreeDepthExamples.lean`) formalizes the Section 3.1 NP-completeness conjecture (`main.tex:279-300`) as a `Prop` via `Cslib.Complexity.NPComplete`.

## Modules & Main Results

All declarations live in `namespace Papers.arxiv_2110_04637` and are re-exported by `Papers/arxiv_2110_04637.lean`.

| Source reference (`main.tex`) | Module | Key Lean declarations |
| :--- | :--- | :--- |
| Sec. 3, Branching Factor & Level (`L266-271`) | `Defs.lean` | `IsSpanningTree`, `level`, `treeHeight`, `branchingFactor`, `branchingFactor_root`, `branchingFactor_of_ne_root`, `branchingFactor_add_one_eq_degree` |
| Sec. 3, Delayed Start (`L274`) | `Defs.lean` | `TreeStepSchedule`, `minStepDepth`, `delayed_start_lower_bound`, `TreeStepSchedule.level_add_branchingFactor_le`, `TreeStepSchedule.treeHeight_le` |
| Sec. 3.1, Problem 1 (`L289-296`) | `Defs.lean` | `IsAncestorEdge`, `AncestorEdgeColoring`, `AncestorEdgeColorable`, `ancestorChromaticIndex`, `problem1OptColors`, `ancestorEdgeColorable_card_sub_one` |
| Sec. 1–2.1, Eqs. (1)–(2), Fig. 1, Sec. 5 (`L113-156, L539`) | `QuantumAnsatz.lean` | `maxCutHamiltonian`, `maxCutEdgeUnitary`, `maxCutUnitary`, `maxCutUnitary_eq_noncommProd_edges`, `qaoaState`, `fullEdgeCircuit`, `fullEdgeCircuit_neg_gamma_eq_phase_maxCutEdge`, `fullEdgeCircuit_two_gamma_eq_phase_maxCutEdge`, `successProb` |
| Sec. 2.2, Rooted-Tree CNOT Reduction (`L176-206`) | `QuantumAnsatz.lean` | `ValidTreeEdgeOrder`, `reducedEdgeCircuit`, `ansatz_cnot_reduction_eval_eq`, `optimizedAnsatzCircuit_cnotCount`, `exists_validTreeEdgeOrder_of_schedule`, `reduced_ne_full_at_level_two` |
| Sec. 2.2, `C_n` Step Separation (`L187, Fig. 3`) | `TreeDepthExamples.lean` | `chromaticIndex_cycleGraph_even`, `chromaticIndex_cycleGraph_odd`, `chromaticIndex_cycleGraph_six`, `isSpanningTree_cycleGraph_pathTree`, `minStepDepth_pathTree`, `two_mul_treeHeight_ge_of_cycleGraph` |
| Sec. 3, Height vs. Depth Trees (`L213-260, Figs. 4, 6`) | `TreeDepthExamples.lean` | `diff_height_same_depth`, `same_height_diff_depth` |
| Sec. 3.1, Problem 1 vs. Step Schedule (`L289-296`) | `TreeDepthExamples.lean` | `exists_ancestorColorable_two_not_stepSchedule_two` |
| Sec. 3.1, NP-Completeness Conjecture (`L279-300`) | `TreeDepthExamples.lean` | `Problem1Instance`, `encProblem1`, `Problem1Decision`, `Problem1NPCompleteConjecture` |
| Sec. 4, Cost Function Eq. (3) (`L319-334`) | `Algorithm.lean` | `vertexCost`, `vertexCost_pos_iff`, `vertexCost_eq_zero_iff`, `vertexCost_neg_iff`, `vertexCost_strictAnti_level`, `vertexCost_strictMono_level` |
| Sec. 4, Algorithm 1 & Lemma 2 (`L336-393`) | `Algorithm.lean` | `algorithm1`, `algorithm1Tree`, `sum_frontier_bound_eq`, `runAlg_frontier_length_le`, `algorithm1_scanWork_le_sum`, `algorithm1_work_le`, `algorithm1_isSpanningTree`, `algorithm1_validTreeEdgeOrder`, `algorithm1_satisfies_problem1`, `algorithm1_work_isBigO`, `algorithm1_work_isBigO_sparse`, `algorithm1_work_isBigO_dense`, `lemma_1_algorithm1_spec`, `algorithm1_ansatz_equiv` |
| Non-degenerate Joint Witnesses | `Algorithm.lean` | `witness_cycleGraph6`, `witness_completeGraph4`, `selectBestEdge_zero_init_negative_note` |

### Upstream Library Reuse

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.cycleGraph`, `SimpleGraph.maxDegree`, `Asymptotics.IsBigO`, `Matrix`, `EuclideanSpace`.
- **`PaperLib`**: `PaperLib.Combinatorics.SimpleGraph.RootedTree` (`SimpleGraph.vertexLength`, `IsTree.IsAncestor`, `IsTree.IsChild`, `IsTree.childrenFinset`, `IsTree.treeParent`, `IsTree.uniquePath`, `IsTree.ancestorFinset`).
- **`TauCeti`**: `TauCeti.Combinatorics.SimpleGraph.Coloring.Edge` (`SimpleGraph.EdgeColoring`, `SimpleGraph.EdgeColorable`, `SimpleGraph.chromaticIndex`).
- **`CslibFrontier`**: `CslibFrontier.Computability.Circuit.Quantum.Basic` & `GateMatrix` (`Cslib.Quantum.Qubits`, `Gate`, `PlacedGate`, `Circuit`, `Gate.hadamard`, `Gate.cnot`, `Gate.not`, `ket`) and `CslibFrontier.Computability.Complexity.Reduction` (`Cslib.Complexity.NPComplete`, `Turing.MultiTapeTM.{encPair, encList, encNat}`).

## Formalization Notes

During formalization of `arXiv:2110.04637` (`main.tex`), we recorded three subtle conventions and discrepancies between literal formulations in the source text and their intended circuit/algorithmic semantics, each accompanied by a compiling theorem under standard Lean axioms:

1. **Unordered Problem 1 vs. Ordered Circuit Step Scheduling (`main.tex:289-296`, `arXiv:2110.04637`)**:
   Condition (ii) of Problem 1 literally requires only that no edge receives the *same* color as any of its ancestors (`c(e₁) ≠ c(e₂)`), without requiring a linear order on colors (`c(e₁) < c(e₂)`). Because colors represent sequential circuit time steps in Section 2.2 (`main.tex:180, 187`), an unordered Problem 1 coloring can strictly undercount the minimum number of circuit execution steps. We formalize both notions (`AncestorEdgeColorable` / `ancestorChromaticIndex` for literal Problem 1, and `TreeStepSchedule` / `minStepDepth` for ordered circuit steps), prove `ancestorChromaticIndex ≤ minStepDepth`, and prove a strict separation on the 5-vertex centered path `treeSymmetric5` in `Papers.arxiv_2110_04637.exists_ancestorColorable_two_not_stepSchedule_two`: `treeSymmetric5` is 2-colorable under Problem 1 (colors `0` on `(0,1)` and `(3,4)`, `1` on `(1,2)` and `(0,3)`), yet every ordered `TreeStepSchedule` requires at least 3 steps.

2. **Eq. (2) vs. Fig. 1 Rotation-Angle Convention (`main.tex:143, 152`, `arXiv:2110.04637`)**:
   Eq. (2) (`main.tex:143`, where the product index is also written `\Pi_{(i,j)\in E}` alongside `Z_j Z_k`) defines the edge unitary as `exp(-i γ (I - Z_j Z_k) / 2) = e^{-iγ/2} exp(+i (γ / 2) Z_j Z_k)`, whereas Fig. 1 (`main.tex:152`) draws `CNOT · R_z(2γ) · CNOT = exp(-i γ Z_j Z_k) = e^{-iγ} U(H_P^{(j,k)}, -2γ)`. In `Papers/arxiv_2110_04637/QuantumAnsatz.lean` we prove both exact phase identities (`fullEdgeCircuit_neg_gamma_eq_phase_maxCutEdge` for `R_z(-γ)` matching `U(H_P^{(j,k)}, γ)`, and `fullEdgeCircuit_two_gamma_eq_phase_maxCutEdge` for `R_z(2γ)` matching `U(H_P^{(j,k)}, -2γ)`), together with the concrete non-proportionality witness `Papers.arxiv_2110_04637.fullEdgeCircuit_two_gamma_not_prop_maxCutEdge_pi_div_two` at `γ = π / 2`. Our CNOT-reduction theorem (`ansatz_cnot_reduction_eval_eq`) is proved for arbitrary rotation angle `θ : ℝ`, so it applies uniformly to both conventions.

3. **Algorithm 1 Line 9 Initialization (`c = 0`) and Pseudocode Typographical Notes (`main.tex:334, 346, 350, 361`, `arXiv:2110.04637`)**:
   - Line 9 of Algorithm 1 (`main.tex:350`) initializes the running maximum cost to `c = 0` rather than `-∞`. When all candidate frontier edges originate from vertices with `u_{bf} > B`, every candidate has strictly negative cost `C_u < 0`, so the `if cost > c` guard on Line 12 never fires and the algorithm retains `edges_to_add[0]` rather than comparing negative costs as described in the prose (`main.tex:334`). This is witnessed concretely in `Papers.arxiv_2110_04637.selectBestEdge_zero_init_negative_note`.
   - Line 20 (`main.tex:361`) writes "Remove all edges of the form `(*, q)` from `edges_to_add`" where `y` (the newly visited endpoint from Line 18) is the intended variable; `algStep` filters `edge.2 ≠ y`. Line 5 (`main.tex:346`) also increments `r_{bf}` from `0` to `1` during initialization before adding children of `r`; `initAlgState` reproduces this faithfully.
   - Lemma 2 (spanning-tree correctness, Problem 1 and Section 2.2 ordering compliance, and `O(Δ · n²)` complexity) holds verbatim under this exact executable implementation (`lemma_1_algorithm1_spec`, `algorithm1_work_isBigO`).
