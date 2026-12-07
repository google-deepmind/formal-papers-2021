# Formalization of *Promise Constraint Satisfaction and Width*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Albert Atserias and Víctor Dalmau, *Promise Constraint
Satisfaction and Width* (`arXiv:2107.05886v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Promise Constraint Satisfaction and Width*
- **Author(s)**: Albert Atserias, Víctor Dalmau
- **Copyright**: Copyright © 2021 Albert Atserias, Víctor Dalmau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.05886 (`arXiv:2107.05886v1`, submitted 2021-07-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All declarations live in `namespace Papers.arxiv_2107_05886` and are re-exported by
`Papers/arxiv_2107_05886.lean`.

The formalization proves all original results of Sections 1–6 of `arXiv:2107.05886` unconditionally
under standard Lean axioms:

1. **Minions, Free Structures, and Width Transfer (§2–§3)**: Polymorphism minions, free structures,
   Example 1 (WNUs via reflexivity of free structures), Observations 1 and 2, the Baker–Pixley
   width-3 theorem for majority polymorphisms and Example 2 (`K_2` has width 3), and Theorem 2
   (BBKO gadget transfer of bounded width and linear-density / total-size sublinear width along
   minion homomorphisms).
2. **Main Structural Theorem and Algebraic/Hierarchy Consequences (§4–§5)**: Finite Erdős–Rényi
   uniform hypergraph probability space, Lemmas 3–5 (non-homomorphism and sparsity bounds), boundary
   sets (`IsBoundarySet`, type-1 and type-2 boundaries, both general `r`-uniform and sharp digraph
   `r = 2` boundary-rate lemmas), local consistency (Lemmas 8–10: `co:csatisfiable`, `le:double`,
   `lem:consistent`), Theorem 3 (`reflexive_of_sublinearWidth` and `reflexive_of_boundedWidth`),
   Corollary 2 (`exists_wnu_of_sublinearWidth`), the unlabeled `(2-IN-4-SAT, 4-NAE-SAT)` WNU
   counterexample lemma (`main.tex:1101`), Lemma 2 (`exactly_nae_hasSAWidth_two`), and Corollary 3
   (Sherali–Adams width 2 vs. non-sublinear width separation).
3. **Approximate Graph Coloring (§6)**: Theorem 4 (`approxColoring_width_tfae`) and the
   introductory corollary (`not_hasSublinearWidth_completeGraph`), Theorem 5
   (`wigderson_width_four_upper_bound`), Theorem 6 upper and lower bounds
   (`approxColoring_width_upper_bound`, `approxColoring_width_lower_bound`), and Theorem 7
   (multi-tape Turing-machine subexponential-time/space approximate graph coloring algorithm built
   on `Cslib.Complexity.UGraphInstance`, `Cslib.Complexity.TwoSAT`, and
   `CslibFrontier.Computability.Machines.Turing.MultiTape`).

### Scope Notes

- **Theorem 1 (`th:width`, `main.tex:759–766`)** is a cited background theorem of Barto–Kozik
  (2014) and Barto (2016) stated for exposition in §3 and is not invoked by any proof in this
  formalization: the `K_2` majority example is proved directly from scratch via Baker–Pixley
  (`hasWidth_three_of_majority`, `completeGraphTwo_hasWidth_three`), and the sublinear-width to WNU
  direction follows directly from `exists_wnu_of_sublinearWidth`.
- **Theorem 2 (`th:minorwidth`, `main.tex:822`)**: Item 1 is formalized directly as
  `hasBoundedWidth_of_minionHom`. For Item 2, the BBKO gadget reduction constructs an auxiliary
  instance `I'` whose domain size scales with `|I| + ∑_R |R^I|` rather than `|I|` alone, so on
  dense instances `|I'|` can grow superlinearly in `|I|` and vertex-count sublinear width
  `k(|I|) = o(|I|)` does not transfer directly via that gadget construction. Item 2 is therefore
  formalized in its two valid gadget-transfer forms: linear-density sublinear width
  (`hasLinearDensitySublinearWidth_of_minionHom`) and total-size sublinear width
  (`hasTotalSizeSublinearWidth_of_minionHom`). Corollary 2 (`exists_wnu_of_sublinearWidth`) still
  holds unconditionally for vertex-count sublinear width because the probabilistic lower bound
  produces counterexample instances with linearly many tuples
  (`exists_sparse_nonhomomorphic_linearEdges`).
- **Theorem 3 (`the:main`, `main.tex:1028`)**: `reflexive_of_sublinearWidth` and
  `reflexive_of_boundedWidth` include the minimal non-degeneracy side condition
  `hr : 2 ≤ totalArity σ ∨ ∀ R : σ.Sym, (T.rel R).Nonempty` (with the `2 ≤ totalArity σ` case also
  provided directly as `reflexive_of_sublinearWidth_arity_ge_two`). This rules out the degenerate
  edge case where `totalArity σ < 2` (so every relation symbol is nullary or unary and the binary
  projection composition hypothesis is vacuous) and `T` has an empty nullary or unary relation
  (`R^T = ∅`), in which case `T` is not reflexive even when the template has bounded width.
- **Theorem 7 (`thm:algorithm`, `main.tex:2224–2269`)** is formalized in three complementary
  multi-tape Turing-machine theorems in `Algorithm.lean` without assuming computability of `q` or
  arbitrary real numbers `ε`:
  - `approxColoring_subexp_uniform`: a single uniform multi-tape Turing machine on `(G, k)` running
    in time and space `2^{O((k + 1) · log(n + k + 2))}` that works for every real `ε ∈ (0, 1/2)`
    and every `q(n) = Ω(n^ε)` (`q(n) ≥ 3`) once `k ≥ A ⌈n^{1 - 2ε}⌉ + B`.
  - `approxColoring_subexp_of_schedule`: a standalone multi-tape Turing machine
    `UGraphInstance → List ℕ` for any real `ε ∈ (0, 1/2)`, any `q(n) = Ω(n^ε)` (`q(n) ≥ 3`), and
    any polynomial-time unary width schedule `k₀(n) = Θ(n^{1 - 2ε})`, running in time and space
    `2^{O((n^{1 - 2ε} + 1) · log(n + 2))}`.
  - `approxColoring_subexp_rat`: an unconditional standalone multi-tape Turing machine
    `UGraphInstance → List ℕ` for every rational `ε = a / b ∈ (0, 1/2)` and every `q(n) = Ω(n^{a/b})`
    (`q(n) ≥ 3`), discharging the width schedule in polynomial time via `ratWidth`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2107_05886.lean` | Public re-export umbrella for the package |
| `Defs.lean` | Finite signatures, relational structures, homomorphisms, `k`-consistency, minions, WNU, Sherali–Adams, `s-IN-r-SAT`, `r-NAE-SAT` |
| `Minions.lean` | Free structures, Example 1, Observations 1–2, Baker–Pixley width-3 theorem, Example 2 (`K_2`) |
| `WidthTransfer.lean` | BBKO gadget reduction and Theorem 2 (bounded-width and sublinear-width transfer) |
| `HypergraphSpace.lean` | Finite Erdős–Rényi `r`-uniform hypergraph probability space and moment/count bounds |
| `Probabilistic.lean` | Lemmas 3, 4, and 5 (`prob_homomorphic_le_p1`, `prob_not_sparse_le_p2`, `exists_sparse_nonhomomorphic`) |
| `BoundarySets.lean` | Boundary sets, type-1/type-2 boundary lemmas, `lot_of_boundaries`, and sharp digraph `lot_of_boundaries_digraph` |
| `Consistency.lean` | Small-substructure satisfiability (`co:csatisfiable`), double-size extension (`le:double`), and `k`-strategy (`lem:consistent`) |
| `MainTheorem.lean` | Theorem 3, Corollary 2, Unlabeled Lemma (`main.tex:1101`), Lemma 2 (`le:ExNAE`), Corollary 3 (`cor:separation`) |
| `ApproxColoring.lean` | Theorem 4, Introductory Corollary (`main.tex:366`), Theorem 5 (Wigderson width 4), Theorem 6 Part 1 |
| `ApproxColoringLower.lean` | Theorem 6 Part 2 (lower bound via `r = 2` digraph consistency construction) |
| `AlgorithmPolyTime.lean` | Executable coloring core on `Cslib.Complexity.UGraphInstance` + `TwoSAT.assignment`, polynomial-time certificates, and `ratWidth` |
| `AlgorithmStrategy.lean` | Soundness of `computeStrategy`, list-2-coloring via `TwoSAT`, closed-neighborhood coloring, and greedy packing |
| `Algorithm.lean` | Round soundness, halving offset recurrence, and Theorem 7 (`approxColoring_subexp_{uniform,of_schedule,rat}`) |
| `NonVacuity.lean` | Unconditional non-degenerate joint-hypothesis witnesses for the headline theorems |

## Statement Coverage

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Intro Corollary (`main.tex:366`) | `not_hasSublinearWidth_completeGraph` |
| Example 1 (`ex:WNU`, `main.tex:584`) | `wnu_iff_freeStructure_reflexive` |
| Observation 1 (`obs:homtofree`, `main.tex:612`) | `hom_to_freeStructure` |
| Observation 2 (`obs:freeminorhom`, `main.tex:659`) | `exists_minionHom_to_pol_freeStructure` |
| Example 2 (`ex:majority`, `main.tex:771`) | `hasWidth_three_of_majority`, `completeGraphTwo_hasWidth_three` |
| Theorem 2 (`th:minorwidth`, `main.tex:822`) | `hasBoundedWidth_of_minionHom`, `hasLinearDensitySublinearWidth_of_minionHom`, `hasTotalSizeSublinearWidth_of_minionHom` |
| Theorem 3 (`the:main`, `main.tex:1028`) | `reflexive_of_sublinearWidth`, `reflexive_of_sublinearWidth_arity_ge_two`, `reflexive_of_boundedWidth` |
| Corollary 2 (`cor:wnus`, `main.tex:1068`) | `exists_wnu_of_sublinearWidth`, `exists_wnu_of_boundedWidth` |
| Unlabeled Lemma (`main.tex:1101`) | `exactlyTwoFour_naeFour_wnu_not_sublinearWidth` |
| Lemma 2 (`le:ExNAE`, `main.tex:1143`) | `alternatingThreshold_isPolymorphism`, `exactly_nae_hasSAWidth_two` |
| Corollary 3 (`cor:separation`, `main.tex:1195`) | `separation_saWidth_vs_sublinearWidth` |
| Lemma 3 (`le:nohomomorphic`, `main.tex:1310`) | `prob_homomorphic_le_p1` |
| Lemma 4 (`le:lowdensity`, `main.tex:1353`) | `prob_not_sparse_le_p2` |
| Lemma 5 (`le:largev`, `main.tex:1386`) | `exists_sparse_nonhomomorphic`, `exists_sparse_nonhomomorphic_linearEdges` |
| Unlabeled Boundary Lemma (`main.tex:1443`) | `boundarySet_of_type1`, `boundarySet_of_type2` |
| Lemma (`le:lotofboundaries`, `main.tex:1489`) | `lot_of_boundaries` |
| Lemma (`co:csatisfiable`, `main.tex:1594`) | `substructure_hasHom_of_boundary_rate` |
| Lemma (`le:double`, `main.tex:1622`) | `consistentWith_double_of_boundary_rate` |
| Lemma (`lem:consistent`, `main.tex:1658`) | `kConsistent_of_boundary_rate`, `kConsistent_of_sparse`, `kConsistent_of_sparse_digraph` |
| Lemma (`le:lotofboundaries2`, `main.tex:1777`) | `lot_of_boundaries_digraph` |
| Theorem 4 (`thm:charactcoloring`, `main.tex:1880`) | `approxColoring_width_tfae` |
| Theorem 5 (`th:ubapproxcoloring`, `main.tex:1916`) | `wigderson_width_four_upper_bound` |
| Theorem 6 (`thm:genericbounds`, `main.tex:1984`) | `approxColoring_width_upper_bound`, `approxColoring_width_lower_bound` |
| Theorem 7 (`thm:algorithm`, `main.tex:2224`) | `approxColoring_subexp_uniform`, `approxColoring_subexp_of_schedule`, `approxColoring_subexp_rat` |

## Upstream Libraries Used

- **Mathlib**: `SimpleGraph`, `FirstOrder.Language`, `Finset`, `Fintype`, `Real.rpow`, `Real.log`,
  `Nat.log`, `Nat.ceil`, `convexHull`, `List.TFAE`.
- **Cslib**: `Cslib.Complexity.UGraphInstance`, `Cslib.Complexity.TwoSAT`, `Cslib.Logic.PL.CNF`.
- **CslibFrontier**: `Turing.MultiTapeTM.ComputableInPolyTime`, `ComputableInO`,
  `ComputableInPolyTime.exists_computableInO_pad`, `encUGraph`, `encUnary`, `encNat`, `encPair`,
  `encList`, `computableInPolyTime_assignment`.
