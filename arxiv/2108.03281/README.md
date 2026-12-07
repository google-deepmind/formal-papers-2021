# Globally optimizing QAOA circuit depth for constrained optimization problems (`arXiv:2108.03281`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, analytical theorems, algebraic reformulations, integer-programming characterizations, greedy covering analysis, and Example 1 computations from Herrman, Treffert, Ostrowski, Lotshaw, Humble, and Siopsis (`arXiv:2108.03281`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Globally optimizing QAOA circuit depth for constrained optimization problems*
- **Author(s)**: Rebekah Herrman, Lorna Treffert, James Ostrowski, Phillip C. Lotshaw, Travis S. Humble, George Siopsis
- **Copyright**: Copyright © 2021 Rebekah Herrman, Lorna Treffert, James Ostrowski, Phillip C. Lotshaw, Travis S. Humble, George Siopsis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.03281 (`arXiv:2108.03281v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every analytical result in `main.tex` is formalized in `namespace Papers.arxiv_2108_03281` and exported via `Papers/arxiv_2108_03281.lean`. Section 5 (Table 3 and Figs. 5–6) reports empirical Gurobi/heuristic benchmark measurements on external SATLIB `.cnf` files that are not bundled in the preprint source and therefore lie outside the Lean formalization; the analytical observation drawn from those experiments in Sections 5–6 ("minimizing the number of substitutions does not necessarily minimize the maximum degree") is formalized and proved directly in `minSubs_not_implies_minMaxDegree`.

The formalization builds on canonical upstream carriers rather than duplicating them:
- **`Mathlib`**: `SimpleGraph`, `Hypergraph`, `SimpleGraph.Coloring`, `SimpleGraph.IsBipartite`, `unitaryGroup`, `Matrix.diagonal`, `Finset`, `Sym2`.
- **`TauCeti`**: `SimpleGraph.EdgeColoring`, `SimpleGraph.EdgeColorable`, `SimpleGraph.chromaticIndex` (`TauCeti.Combinatorics.SimpleGraph.Coloring.Edge`).
- **`PaperLib`**: `Hypergraph.lineGraph`, `SimpleGraph.toHypergraph` (`PaperLib.Combinatorics.Hypergraph.Defs`, `PaperLib.Combinatorics.Hypergraph.TreeLike`).
- **`Cslib` / `CslibFrontier`**: `Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.Clause`, `Cslib.Logic.PL.CNF` (`CslibFrontier.Logics.Propositional.CNF`), and `Cslib.Quantum.{Qubits, ket, Gate, PlacedGate, Circuit, Circuit.matrix, Circuit.eval}` (`CslibFrontier.Computability.Circuit.Quantum.Basic`).

## Modules & Main Results

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Vizing's theorem (Sec. 1 & 2.3.1, lines 97, 180) | `Vizing.lean` | `edgeColorable_maxDegree_add_one`, `chromaticIndex_eq_maxDegree_or_succ`, `toHypergraph_chromaticIndex_eq` |
| QAOA operators, layered circuits & Theorem 1 (Sec. 2.1–2.2, lines 111–138) | `QAOA.lean` | `PUBOInstance`, `uniformSuperposition`, `phaseUnitary`, `mixerLayer`, `qaoaState`, `puboScheduleEquivColoring`, `qaoaCircuitOfColoring_depth`, `qaoaCircuitOfColoring_eval`, `minQAOADepth_eq_chromaticIndex_add_one`, `minQAOADepth_toHypergraph_eq_maxDegree_add`, `theorem1_nondegenerate_witness` |
| Linear 3-SAT formulation, dualization & degrees (Sec. 2.3.1, lines 140–187) | `SATFormulations.lean` | `ThreeClause`, `linear_obj_le_numSat`, `exists_linear_obj_eq_numSat`, `linear_unconstrained_le_numSat`, `exists_linear_unconstrained_eq_numSat`, `card_linearAncillas`, `linearDerivedGraph`, `linearDerivedGraph_degree_clauseZ`, `linearDerivedGraph_degree_slack`, `linearDerivedGraph_degree_var`, `linearDerivedGraph_degree_var_bounds`, `linearDerivedGraph_maxDegree` |
| Product 3-SAT formulation & Table 1 (Sec. 2.3.2, lines 190–232) | `SATFormulations.lean` | `ThreeClause.clauseProduct_eq_ite`, `sum_clauseProduct_eq_numUnsat`, `sum_clauseProduct_list_eq_countUnsat`, `productDerivedHypergraph`, `table1_expansions`, `table1_degrees` |
| GVS constraints, Theorem 2 (`thm:simplesplitdegree`) & Eqs. (9)–(11) (Sec. 3, lines 331–410) | `GVS.lean` | `exists_gvsSlacks_iff_prod`, `GVSDecomposition`, `GVSDecomposition.subGraph_degree_slack1`, `GVSDecomposition.subGraph_degree_slack2`, `GVSDecomposition.subGraph_degree_slack_mem`, `GVSDecomposition.subGraph_degree_var`, `GVSDecomposition.subGraph_degree_sub`, `GVSDecomposition.subGraph_degrees_threeSAT`, `GVSDecomposition.card_gvsAncillas_threeSAT`, `GVSDecomposition.fullGraph_degrees_threeSAT`, `theorem2_nondegenerate_witness` |
| Covering graph, GVS IP Eqs. (15)–(21), Algorithm 1 & separation (Sec. 4–6, lines 498–683, 740, 787) | `IntegerProgram.lean` | `coveringGraph_isBipartite`, `card_allCandidatePairs_le`, `GVSIPSolution`, `GVSIPSolution.penalty_bounds`, `GVSIPSolution.objective_le_iff_lex`, `GVSIPSolution.toPlan_maxDegree_le`, `ThreeSATGVSPlan.toIPSolution`, `greedyCoveringPlan`, `greedyCoveringPlan_card_le`, `minSubs_not_implies_minMaxDegree` |
| Example 1 (`3satexample`, Figs. 1–3, Table 2, Sec. 2.4 & 3.2.1, lines 238–329, 412–494, 549–587) | `Example1.lean` | `example1`, `example1_sets_and_table2`, `example1_linear_summary`, `example1_product_depth`, `example1OptimalPlan`, `example1_gvs_degrees`, `example1_gvs_exact_depth` |
| Example 1 global IP optimality & greedy sensitivity (Sec. 4.1.1–4.2, Fig. 4, lines 589–683) | `Example1Opt.lean` | `example1OptimalIP_values`, `example1_ip_global_optimum_unique`, `example1_greedy_tie_break_sensitivity` |

## Formalization Notes

During formalization of `arXiv:2108.03281` (`main.tex`), four local algebraic/indexing slips were identified in intermediate formulas; each admits a sharp repair with identical variable supports, so every downstream graph, degree bound, Example 1 number, and main theorem holds intact.

1. **Sign of `z_c` in the dualized linear 3-SAT constraint (`main.tex:157-176, 270`, `arXiv:2108.03281`)**:
   - In Section 2.3.1 (`main.tex:157-171`), negating the clause inequality `S_c ≥ z_c` produces `3 - S_c ≤ 3 - z_c`, whereas the preprint writes `3 - S_c ≤ 2 + z_c` and dualizes `f_c = (3 - S_c) + δ_{c,1} + δ_{c,2} - (2 + z_c)` (and similarly `-x₁ - x₂ + x₃ - z₁ ≤ 0` on `main.tex:270`).
   - Under `paperLinearResidual`, setting `z_c = 1` on a falsified clause (`S_c = 0`) admits a zero-penalty slack solution (`δ₁ = δ₂ = 0`), while `z_c = 1` on a satisfied clause with `S_c = 3` admits no zero-penalty slack (`Papers.arxiv_2108_03281.linearPenalty_paper_counterexample`; see also `Papers.arxiv_2108_03281.example1_line270_counterexample`).
   - **Sharp repair**: `linearResidual` uses `(3 - S_c) + z_c + δ_{c,1} + δ_{c,2} - 3`, which has the identical variable support `{x_i, z_c, δ_{c,1}, δ_{c,2}}` (preserving `card_linearAncillas` and `linearDerivedGraph`) and yields exact Max-3-SAT equivalence for every penalty weight `λ > 1` (`linear_unconstrained_le_numSat`, `exists_linear_unconstrained_eq_numSat`).

2. **Missing non-empty co-occurrence guard in the linear vertex-degree formula (`main.tex:184`, `arXiv:2108.03281`)**:
   - Section 2.3.1 writes `deg(x_i) = 5|C_{x_i}| - ∑_{j ≠ i} (|C_{x_i, x_j}| - 1)` without restricting the sum to variables `j` that co-occur with `x_i` (`C_{x_i, x_j} ≠ ∅`). Over `ℤ`, each non-co-occurring variable contributes `-(0 - 1) = +1`: on Example 1's variable `x₃` (which never co-occurs with `x₅`), the unrestricted sum evaluates to `10`, whereas the true degree in `linearDerivedGraph` is `9` (`Papers.arxiv_2108_03281.linearDegree_paper_sum_counterexample`).
   - **Sharp repair**: restricting the sum to `j ≠ i` with `(coClauses I i j).Nonempty` yields the exact degree for every variable (`linearDerivedGraph_degree_var`), matching all five degrees `(13, 13, 9, 10, 9)` and `Δ = 13` in Example 1 (`example1_linear_summary`).

3. **Slack sign in the first GVS constraint Eq. (7) (`main.tex:343, 421-423`, `arXiv:2108.03281`)**:
   - Eq. (7) writes `u = ∑_{i ∈ S} x_i - ∑_{k=1}^m δ_k - (|S| - 1)` with a minus sign before the slack sum (and `main.tex:421-423` omits `-1` and reverses the slack signs in the Example 1 display). For `|S| = 2, m = 1`, `x = (0, 0), u = 0` has no binary slack satisfying Eq. (7), while `x = (1, 1), u = 0` is spuriously feasible with `δ = 1, δ' = (1, 1)` (`Papers.arxiv_2108_03281.gvsConstraint_paper_counterexample`).
   - **Sharp repair**: flipping the slack sign to `+ ∑_{k=1}^{|S|-1} δ_k` in `gvsConstraint1` gives the standard McCormick/Fortet binary linearization enforcing `u = ∏_{i ∈ S} x_i` exactly (`exists_gvsSlacks_iff_prod`), on the identical variable support and derived graph used in Theorem 2 (`subGraph_degree_var`, `fullGraph_degrees_threeSAT`).

4. **Clause summation in GVS IP linking constraint Eq. (19) (`main.tex:540`, `arXiv:2108.03281`)**:
   - Eq. (19) writes `∑_{c ∈ C} z(c, s_{i,j}, x_k) - y_{s_{i,j}} ≤ 0`. Combined with Eq. (18) (each clause covered once), summing over all clauses forces `∑_s y_s ≥ |C|` and forbids reusing any substitution across two or more clauses; in particular, Example 1's own solution (`y_{1,3} = 1`, covering both `c₀` and `c₁`) violates Eq. (19) (`2 - 1 = 1 > 0`, `Papers.arxiv_2108_03281.ipConstraint19_paper_counterexample`).
   - **Sharp repair**: the per-clause constraint `z(c, s) ≤ y_s` (`∀ c ∈ C`, matching the paper's own explicit instantiation for Example 1 at `main.tex:609-610`) makes `GVSIPSolution` sound and complete for `ThreeSATGVSPlan` (`toPlan_maxDegree_le`, `ThreeSATGVSPlan.toIPSolution`) and confirms `u₁₃, u₂₅` as Example 1's unique global optimum (`example1_ip_global_optimum_unique`).

5. **Example 1 GVS exact depth reconciliation (`main.tex:433, 492, 628`, `arXiv:2108.03281`)**:
   - With `Δ = 8`, Vizing's theorem alone bounds the GVS depth to `{9, 10}` (as stated at `main.tex:433, 492`), while `main.tex:628` writes "at most nine". By exhibiting an explicit proper 8-edge-coloring of Example 1's 13-vertex, 29-edge GVS derived graph (`Papers.arxiv_2108_03281.example1_gvs_exact_depth`), we verify that the graph is class 1 (`χ' = Δ = 8`), so the exact one-iteration QAOA depth is indeed `9`.
