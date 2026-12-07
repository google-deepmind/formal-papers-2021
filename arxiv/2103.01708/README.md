# PyQUBO: Python Library for Mapping Combinatorial Optimization Problems to QUBO Form

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical formulations, QUBO–Ising equivalence,
expression AST compiler, Rosenberg quadratic order reduction, integer encodings, combinatorial
optimization Hamiltonians, logical-gate constraints, multi-bit binary multiplier QUBO, and
sorted-array set-operation bounds presented in Mashiyat Zaman, Kotaro Tanahashi, and Shu Tanaka,
*"PyQUBO: Python Library for Mapping Combinatorial Optimization Problems to QUBO Form"*
(`arXiv:2103.01708v1`).

## Source & Attribution

- **Title**: *PyQUBO: Python Library for Mapping Combinatorial Optimization Problems to QUBO Form*
- **Author(s)**: Mashiyat Zaman, Kotaro Tanahashi, Shu Tanaka
- **Copyright**: Copyright © 2021 Mashiyat Zaman, Kotaro Tanahashi, Shu Tanaka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.01708 (`arXiv:2103.01708v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`) for the Lean 4 formalization code (see `formalization.yaml`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical models, algebraic transformations, reduction algorithms,
and exact complexity bounds in `main.tex` (`arXiv:2103.01708v1`)
inside `namespace Papers.arxiv_2103_01708` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Hardware-specific
D-Wave Ocean API listings (Section 9) and empirical runtime/memory benchmark plots
(Section 10.4–10.5, Fig. 7 and Table 1) are outside formal theorem scope; the algebraic
`LogEncInteger` knapsack formulation of Section 9 and the analytical expression/set complexity
bounds of Section 10.3 and 10.5 are formalized directly.

### Modules

- **`Papers/arxiv_2103_01708/QuboIsing.lean`** (Sections 3, 4, 6.1.2; Eqs. 1–11, Codeblock 4):
  Exact penalty reformulations for integer equality (`equalityPenaltyObj`), integer inequality
  (`inequalityPenaltyObj`), and generalized Hamiltonians (`generalizedHamiltonian`); undirected
  graph Ising (`isingHamiltonian`) and QUBO (`quboHamiltonian`) models on `SimpleGraph V`;
  upper-triangular QUBO matrix identity `xᵀ Q x` (`quboHamiltonian_eq_quadraticForm`) and
  symmetrization equivalence (`qubo_matrix_eval_eq_iff_symmetrized`, underlying
  `assert_qubo_equal`); bidirectional QUBO–Ising equivalence (`quboHamiltonian_eq_isingHamiltonian_add_offset`,
  `isingHamiltonian_eq_quboHamiltonian_add_offset`, `qubo_ising_minimizers_eq`); and analysis
  of the example `H = (ab - 1)^2` (`simpleExampleHamiltonian`).
- **`Papers/arxiv_2103_01708/Compiler.lean`** (Sections 6.2.3, 7.2, 10; Codeblocks 5, 7, 10, 11):
  Binary-tree expression AST (`Expr`), set-indexed multilinear polynomial expansion (`expand`,
  `evalPoly_expand`, `evalPoly_mem_lowDegree`), symbolic `Placeholder` compilation via
  `MvPolynomial` (`expandParam`, `evalParamPoly_expandParam`), Rosenberg quadratic `AND`
  penalty (`andPenalty`) with sharp 3-body threshold (`cubicReduction_ge`,
  `cubicReduction_gt_of_ne`, `cubicReduction_sharp`), general `k`-body iterated order reduction
  (`exists_quadratic_order_reduction`), end-to-end AST-to-graph-QUBO compilation soundness
  (`compile_expr_to_qubo`), sorted-array monomial-set equality and merge union with exact
  linear worst-case comparison bounds (`sortedEq_eq_true_iff_toFinset`, `sortedEqSteps_le`,
  `sortedUnion_pairwise_lt`, `toFinset_sortedUnion`, `sortedUnionSteps_le`), and the quadratic
  list-copying cost formula (`two_mul_listCopyCost`).
- **`Papers/arxiv_2103_01708/Encodings.lean`** (Sections 6.3, 7.1, 7.3, 7.4, 9; Eqs. 12–16, Codeblocks 6, 7, 10):
  Number Partitioning Ising formulation (`nppHamiltonian_eq_zero_iff`,
  `nppHamiltonian_eq_ising`, `nppHamiltonian_ge_one_of_odd_sum`, `npp_paper_example`),
  one-hot constraint validation (`oneHotConstraint_eq_zero_iff`, `codeblock6_constraint_example`),
  all four PyQUBO integer encodings (`oneHotEnc_unique`, `unaryEnc_mem_range`,
  `unaryEnc_surjective`, `orderEnc_unique`, `logEnc_mem_range`, `logEnc_surjective`),
  one-hot and log-encoded Knapsack QUBO optimality (`knapsackHamiltonian_minimizer_iff`,
  `exists_knapsackHAZeroIndexed_eq_zero_iff`, `knapsackLogHamiltonian_minimizer_iff`,
  `knapsack_paper_example_optimal`), and an exact reduction bridge to upstream
  `Cslib.Complexity.Knapsack` (`mem_knapsack_iff_zero_indexed_qubo`).
- **`Papers/arxiv_2103_01708/LogicCircuits.lean`** (Section 8; Eqs. 17–20, Codeblocks 8–9, Figs. 2–5):
  Analytical multilinear gate representations (`notGatePoly_eq`, `andGatePoly_eq`,
  `orGatePoly_eq`, `xorGatePoly_eq`, `gatePoly_matches_cslib_interpretation`,
  `gatePolys_mem_lowDegree`), quadratic logical constraints (`notConstEnergy_eq_zero_iff`,
  `andConstEnergy_eq_zero_iff`, `orConstEnergy_eq_zero_iff`, `codeblock8_orConst_example`,
  `exists_xorConstEnergy_eq_zero_iff`), impossibility of an auxiliary-free 3-variable quadratic
  `XOR` penalty (`no_auxiliary_free_quadratic_xor_penalty`), half-adder and full-adder
  constraint Hamiltonians (`exists_halfAdderEnergy_eq_zero_iff_arith`,
  `codeblock9_halfAdder_rows`, `exists_fullAdderEnergy_eq_zero_iff_arith`), and the general
  `(j + 1)`-by-`(k + 1)`-bit binary array multiplier QUBO (`threeBit_multiplier_gate_counts`,
  `exists_multiplierQuboEnergy_eq_zero_iff`, `integer_factoring_via_multiplier_qubo`,
  `threeBit_factoring_twelve_witness`).
- **`Papers/arxiv_2103_01708.lean`**: Umbrella module exporting all four components.

## Source Correspondence

| Source Reference (`main.tex`, `arXiv:2103.01708v1`) | Lean Declaration(s) in `Papers.arxiv_2103_01708` |
| :--- | :--- |
| Sec. 3, Eqs. (1)–(3) (`main.tex:188-204`) | `isGlobalMinimizer_equalityPenaltyObj_iff`, `isGlobalMinimizer_inequalityPenaltyObj_iff` |
| Sec. 4.1–4.3, Eqs. (4), (6)–(7), (10) (`main.tex:215-275`) | `isingHamiltonian`, `quboHamiltonian`, `quboMatrix`, `quboHamiltonian_eq_sum_le`, `quboHamiltonian_eq_quadraticForm`, `quboHamiltonian_eq_isingHamiltonian_add_offset`, `isingHamiltonian_eq_quboHamiltonian_add_offset`, `qubo_ising_minimizers_eq`, `isGlobalMinimizer_generalizedHamiltonian_iff` |
| Sec. 5.1, `assert_qubo_equal` (`main.tex:327`) | `qubo_matrix_eval_eq_iff_symmetrized` |
| Sec. 6.1.2–6.2.2, Eq. (11) & Codeblock 4 (`main.tex:420-456`) | `simpleExampleHamiltonian_eq_qubo`, `simpleExampleHamiltonian_eq_ising`, `simpleExampleHamiltonian_eq_zero_iff` |
| Sec. 6.2.3, Order reduction (`main.tex:459-478`) | `andPenalty_eq_zero_iff`, `cubicReduction_ge`, `cubicReduction_eq_at_and`, `cubicReduction_gt_of_ne`, `cubicReduction_sharp`, `exists_quadratic_order_reduction` |
| Sec. 6.3, Number partitioning (`main.tex:494-525`) | `nppHamiltonian_eq_zero_iff`, `nppHamiltonian_eq_ising`, `nppHamiltonian_ge_one_of_odd_sum`, `npp_paper_example` |
| Sec. 7.1–7.2, `Constraint` & `Placeholder` (`main.tex:531-570`) | `oneHotConstraint_eq_zero_iff`, `codeblock6_constraint_example`, `evalParamPoly_expandParam`, `placeholder_example_eval` |
| Sec. 7.3, `Integer` encodings (`main.tex:573-577, 893`) | `oneHotEnc_unique`, `unaryEnc_mem_range`, `unaryEnc_surjective`, `orderEnc_unique`, `sum_logEncWeight`, `logEnc_mem_range`, `logEnc_surjective` |
| Sec. 7.4 & Sec. 9, Knapsack QUBOs, Eqs. (15)–(16) (`main.tex:579-670, 904-967`) | `exists_knapsackHA_eq_zero_iff`, `knapsackHamiltonian_minimizer_iff`, `exists_knapsackHAZeroIndexed_eq_zero_iff`, `mem_knapsack_iff_zero_indexed_qubo`, `knapsackLogHamiltonian_minimizer_iff`, `knapsack_paper_example_optimal` |
| Sec. 8.1–8.2, Logical gates & constraints (`main.tex:680-717`) | `notGatePoly_eq`, `andGatePoly_eq`, `orGatePoly_eq`, `xorGatePoly_eq`, `gatePoly_matches_cslib_interpretation`, `gatePolys_mem_lowDegree`, `notConstEnergy_eq_zero_iff`, `andConstEnergy_eq_zero_iff`, `orConstEnergy_eq_zero_iff`, `codeblock8_orConst_example`, `exists_xorConstEnergy_eq_zero_iff`, `no_auxiliary_free_quadratic_xor_penalty` |
| Sec. 8.2.1, Half-adder, full-adder & multi-bit multiplier (`main.tex:719-785`) | `exists_halfAdderEnergy_eq_zero_iff_arith`, `codeblock9_halfAdder_rows`, `exists_fullAdderEnergy_eq_zero_iff_arith`, `exists_kBitAdderEnergy_eq_zero_iff`, `exists_kBitAdderTopZeroEnergy_eq_zero_iff`, `threeBit_multiplier_gate_counts`, `exists_multiplierQuboEnergy_eq_zero_iff`, `integer_factoring_via_multiplier_qubo`, `threeBit_factoring_twelve_witness` |
| Sec. 10.1–10.5, AST `expand`, compilation & sorted-array sets (`main.tex:975-1060`) | `evalPoly_polySum`, `evalPoly_polyProd`, `evalPoly_expand`, `evalPoly_mem_lowDegree`, `codeblock10_expand_example`, `compile_expr_to_qubo`, `sortedEq_eq_true_iff_toFinset`, `sortedEqSteps_le`, `toFinset_sortedUnion`, `sortedUnion_pairwise_lt`, `sortedUnionSteps_le`, `two_mul_listCopyCost` |

## Upstream Declarations Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.edgeFinset`, `SimpleGraph.neighborFinset`, `Sym2.lift`, `Matrix`, `Matrix.mulVec`, `dotProduct`, `Finsupp`, `MvPolynomial`.
- **`Cslib`**: `Cslib.BitString`, `Cslib.Circuits.Boolean.Op`, `Cslib.Circuits.Boolean.interpretation`.
- **`CslibFrontier`**: `Cslib.BitString.bitVal`, `Cslib.BitString.signVal`, `Cslib.BitString.bitVal_not`, `Cslib.BitString.monomial`, `Cslib.BitString.monomial_mul`, `Cslib.BitString.lowDegree`, `Cslib.BitString.equivFin`, `Cslib.BitString.val_equivFin_eq_sum`, `Cslib.BitString.val_equivFin_succ`, `Cslib.Circuits.Boolean.maj3`, `Cslib.Circuits.Boolean.toNat_xor_add_two_mul_toNat_maj3`, `Cslib.Complexity.KnapsackInstance`, `Cslib.Complexity.Knapsack`, `Cslib.Complexity.mem_Knapsack_iff_sublist`.

## Formalization Notes

During formalization of `arXiv:2103.01708v1`, three statement discrepancies in the compiled
source (`main.tex`) were identified, witnessed by compiling
counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and paired with sharp repaired statements:

1. **Edge-sum factor of 2 in QUBO-to-Ising linear field (`main.tex:238-244` vs. `main.tex:248-264` and Codeblock 4)**:
   In Section 4.2, Eq. (6) (`main.tex:240`) writes
   `h_i = a_i / 2 + ∑_{j ∈ ∂_i} b_{ij} / 2`, whereas the upper-triangular matrix form
   (`main.tex:249-264`) sets `Q_{ij} = b_{ij}` for `i < j` (counting each undirected edge once)
   and PyQUBO's own `to_ising()` output in Codeblock 4 (`main.tex:447-456`) gives
   `h_a = h_b = -0.25 = b_{ab} / 4`. Under the unordered-edge convention matching the matrix
   form and Codeblock 4, the exact linear field is `h_i = a_i / 2 + ∑_{j ∈ ∂_i} b_{ij} / 4`
   (`Papers.arxiv_2103_01708.quboHamiltonian_eq_isingHamiltonian_add_offset`). Theorem
   `Papers.arxiv_2103_01708.quboToIsingFieldLiteral_not_equiv_constant` proves on `K_2`
   (`a = 0, b_{01} = b_{10} = -1`) that the literal `b_{ij} / 2` formula does not agree with
   `quboHamiltonian` up to any additive constant, while
   `Papers.arxiv_2103_01708.orderedEdge_qubo_not_eq_quboMatrix` confirms that interpreting
   edge sums as ordered pairs instead breaks the matrix identity `H_QUBO(x) = xᵀ Q x` on the
   same `K_2` witness.
2. **Minimizer description of `H = (a b - 1)^2` (`main.tex:420-424`)**:
   The prose before Eq. (11) (`main.tex:420`) describes `H = (a b - 1)^2` as minimized
   when "one of the binary variables `a` or `b` is `1`". Theorem
   `Papers.arxiv_2103_01708.simpleExampleHamiltonian_not_minimized_at_single_one` records that
   `H(1, 0) = H(0, 1) = 1 > 0 = H(1, 1)`, and
   `Papers.arxiv_2103_01708.simpleExampleHamiltonian_eq_zero_iff` proves `H(a, b) = 0` iff
   both `a = 1` and `b = 1`.
3. **1-indexed auxiliary sum in Knapsack `H_A` (`main.tex:582` vs. `main.tex:592-593`)**:
   The Knapsack problem allows total weight `0 ≤ W` (`main.tex:582`), but Eq. (15)
   (`main.tex:592-593`) sums the one-hot weight indicator `y_n` over `n = 1, ..., W`. When no
   item fits (`W = 1`, single item of weight `2`), theorem
   `Papers.arxiv_2103_01708.knapsackHA_no_zero_energy_when_all_too_heavy` proves no state
   achieves `H_A = 0`. Under the natural assumption that item weights are positive and at least
   one item fits (`∃ i, w i ≤ W`), `Papers.arxiv_2103_01708.knapsackHamiltonian_minimizer_iff`
   proves exact optimality of Eqs. (15)–(16); and for unrestricted
   instances (including the empty-knapsack optimum), the 0-indexed variant
   `Papers.arxiv_2103_01708.knapsackHAZeroIndexed` and the `LogEncInteger` formulation
   `Papers.arxiv_2103_01708.knapsackLogHamiltonian_minimizer_iff` hold without side
   conditions.
