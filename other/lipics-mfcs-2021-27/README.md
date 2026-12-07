# Fractional Homomorphism, Weisfeiler-Leman Invariance, and the Sherali-Adams Hierarchy for the Constraint Satisfaction Problem

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2021.27`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, lemmas, claims, theorems, and corollaries from Silvia Butti and Víctor Dalmau's MFCS 2021 paper on fractional isomorphism, fractional homomorphism, $k$-dimensional Weisfeiler–Leman equivalence, and the Sherali–Adams linear programming hierarchy for finite-domain Constraint Satisfaction Problems (CSPs). Every result is proved unconditionally under standard Lean axioms with zero `sorry`s.

## Source & Attribution

- **Title**: *Fractional Homomorphism, Weisfeiler-Leman Invariance, and the Sherali-Adams Hierarchy for the Constraint Satisfaction Problem*
- **Author(s)**: Silvia Butti, Víctor Dalmau
- **Copyright**: Copyright © Silvia Butti and Víctor Dalmau (retained under CC BY 4.0).
- **Source**: `lipics-mfcs-2021-27`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.27; LIPIcs MFCS 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

| Source result | Lean 4 declaration | Module |
| :--- | :--- | :--- |
| Lemma 1 | `Papers.lipics_mfcs_2021_27.lemma_1` | `StarTransform.lean` |
| Theorem 2 (relational structures) | `Papers.lipics_mfcs_2021_27.theorem_2` | `FTreeEquitable.lean` |
| Theorem 2 (simple graphs) | `Papers.lipics_mfcs_2021_27.theorem_2_graph` | `FTreeEquitable.lean` |
| Lemma 3 | `Papers.lipics_mfcs_2021_27.lemma_3` | `TreewidthHom.lean` |
| Theorem 4 | `Papers.lipics_mfcs_2021_27.theorem_4` | `FractionalHom.lean` |
| Theorem 5 (general, nonempty labels) | `Papers.lipics_mfcs_2021_27.theorem_5` | `FractionalHom.lean` |
| Theorem 5 (loopless structures) | `Papers.lipics_mfcs_2021_27.theorem_5_loopless` | `FractionalHom.lean` |
| Claims 6, 7, 8 | `Papers.lipics_mfcs_2021_27.claims_6_7_8` | `FractionalHomBlowUp.lean` |
| Corollary 9 | `Papers.lipics_mfcs_2021_27.corollary_9` | `FractionalHom.lean` |
| Lemma 10 | `Papers.lipics_mfcs_2021_27.lemma_10` | `Applications.lean` |
| Lemma 11 (Part 1: $\mathrm{SA}^k$-feasibility $\iff$ $\mathrm{SA}^k$-polytope) | `Papers.lipics_mfcs_2021_27.lemma_11_part1` | `Applications.lean` |
| Lemma 11 (Part 2: $\mathrm{SA}^{k+r-1}(A, B)$ feasible $\implies P^k(A, B) \neq \emptyset$) | `Papers.lipics_mfcs_2021_27.lemma_11_part2` | `Applications.lean` |
| Claim 12 (Appendix C) | `Papers.lipics_mfcs_2021_27.claim_12` | `TreewidthHom.lean` |

## Module Structure

- `Papers/lipics_mfcs_2021_27.lean`: Top-level umbrella exporting all 13 submodules.
- `Papers/lipics_mfcs_2021_27/Defs.lean`: Finite relational structures, factor graphs, ftrees, tree decompositions and treewidth, star transforms `starStructure`, fractional isomorphism (`FracIso`, `FracIsoK`), fractional homomorphism (`FracHom`, `FracHomK`), equitable partitions, $k$-WL equivalence, BLP, symmetric polymorphisms, and the Sherali–Adams hierarchy (`IsSAFeasible`, `MemSheraliAdamsPolytope`).
- `Papers/lipics_mfcs_2021_27/RationalLP.lean`: Exact rational linear-programming rounding to common positive integer denominators via row-echelon / basic-solution extraction over $\mathbb{Q}$.
- `Papers/lipics_mfcs_2021_27/FractionalIso.lean` & `FractionalIsoGraph.lean`: Equivalence between fractional isomorphism, common equitable partitions, and color refinement for relational structures and simple graphs.
- `Papers/lipics_mfcs_2021_27/FTreeBasics.lean`, `FTreeHom.lean`, & `FTreeEquitable.lean`: Rooted ftrees, homomorphism-count algebra, and **Theorem 2** (`theorem_2`, `theorem_2_graph`).
- `Papers/lipics_mfcs_2021_27/StarTransform.lean`: Star transformation encoding of $k$-tuples and constraints, proving **Lemma 1** (`lemma_1`).
- `Papers/lipics_mfcs_2021_27/FractionalHomBlowUp.lean`: Constraint-indexed rational blow-up construction proving **Claims 6–8** (`claims_6_7_8`).
- `Papers/lipics_mfcs_2021_27/FractionalHom.lean`: **Theorem 5** (`theorem_5`, `theorem_5_loopless`), **Theorem 4** (`theorem_4`), **Corollary 9** (`corollary_9`), and edge-case witnesses.
- `Papers/lipics_mfcs_2021_27/TreewidthHomBasics.lean` & `TreewidthHom.lean`: Parent-depth acyclicity, forest factorization, **Claim 12** (`claim_12`), and **Lemma 3** (`lemma_3`).
- `Papers/lipics_mfcs_2021_27/Applications.lean`: **Lemma 10** (`lemma_10`), **Lemma 11** (`lemma_11_part1`, `lemma_11_part2`), and non-vacuity witnesses (`witness_c6_k3k3_k2`, `witness_order_symmetric_polymorphism`).

## Formalization Notes

1. **Empty-position labels in Theorem 5 (parts 2 and 5).** In Theorem 5, part (2) (`FracHomMatrixCond`) characterizes fractional homomorphism $A \to_f B$ via the existence of left-stochastic matrices $M, N$ satisfying the incidence-matrix inequality $M\,\mathrm{inc}(A) \le \mathrm{inc}(B)\,N$, and for loopless structures part (5) (`FracHomLooplessMatrixCond`) strengthens this to the left-stochastic matrix equality $M\,\mathrm{inc}(A) = \mathrm{inc}(B)\,N$. When the signature contains a relation symbol $R$ and we evaluate at an empty-position label $l = (\emptyset, R)$, both the unguarded matrix inequality (part 2) and the unguarded matrix equality (part 5) can fail on structures with $R$-constraints, as witnessed by `Papers.lipics_mfcs_2021_27.counterexample_theorem_5_empty_label_part2` and `Papers.lipics_mfcs_2021_27.counterexample_theorem_5_empty_label_part5`. Restricting `FracHomMatrixCond` and `FracHomLooplessMatrixCond` to nonempty-position labels (`l.pos.Nonempty`) repairs both conditions, yielding the sharp equivalences proved in `Papers.lipics_mfcs_2021_27.theorem_5` and `Papers.lipics_mfcs_2021_27.theorem_5_loopless`.

2. **Typo repair in Corollary 9 ($A \equiv_k B$ vs. $A \equiv_k A'$).** In the source paper, Corollary 9 contains a typographical error writing $A \equiv_k B$ (where $B$ is the target template) instead of $A \equiv_k A'$ in the closure property for $k$-fractional homomorphism: if $A \to_{f,k} B$ and $A \equiv_k A'$, then $A' \to_{f,k} B$ (for $1 \le k$). The literal paper wording with $A \equiv_k B$ is refuted by `Papers.lipics_mfcs_2021_27.counterexample_corollary_9_literal`, whereas `Papers.lipics_mfcs_2021_27.corollary_9` proves the repaired statement with $A \equiv_k A'$ (`FracIsoK k A A'`).

3. **Constraint-indexed blow-up in Claims 6–8.** In `Papers.lipics_mfcs_2021_27.claims_6_7_8`, given an integer-scaled rational $\mathrm{SA}^1$ solution `sol : SA1IntSolution A B`, the blow-up structures $X_1, X_2$ on `BlowUpCarrier α β sol.den` are constructed with constraints indexed by pairs of original constraints and balanced multiplicity indices, avoiding any potential tuple-collision deduplication. This establishes the three-step chain $A \to X_1 \equiv_1 X_2 \to B$ (`IsHomomorphic A X₁` for Claim 6, `IsHomomorphic X₂ B` for Claim 7, and `HasCommonEquitablePartition X₁ X₂` for Claim 8).

4. **Loopless lift in Lemma 10 ($\mathrm{BLP} \implies \mathrm{SA}^1$).** To bridge general instances (which may repeat variables inside a single constraint tuple) to loopless instances where BLP and $\mathrm{SA}^1$ coincide directly, `Papers.lipics_mfcs_2021_27.lemma_10` constructs a finite loopless lift of $A$ by an elementary pigeonhole argument on `Fin` copies without modifying the target template $B$.

5. **Non-vacuity on intended-domain structures.** `Papers.lipics_mfcs_2021_27.witness_c6_k3k3_k2` instantiates the fractional-isomorphism and $2$-colorability separation on the concrete $6$-vertex graphs $C_6$ and $K_3 \sqcup K_3$ over $K_2$ (showing $C_6 \equiv K_3 \sqcup K_3$, $C_6 \to K_2$, and $K_3 \sqcup K_3 \not\to K_2$, hence $K_3 \sqcup K_3 \to_f K_2$ without a homomorphism). `Papers.lipics_mfcs_2021_27.witness_order_symmetric_polymorphism` constructs explicit symmetric polymorphisms of every arity $m \ge 1$ on the finite linear order $(\mathrm{Fin}\;2, \le)$ via $\min$, witnessing joint inhabitation of the hypotheses of Lemma 10.
