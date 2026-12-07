# Resolution with Symmetry Rule Applied to Linear Equations

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.STACS.2021.58`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pascal Schweitzer and Constantin Seebach, *Resolution with Symmetry Rule Applied to Linear Equations* (LIPIcs STACS 2021, Vol. 187, Article No. 58, pp. 58:1–58:16, DOI: https://doi.org/10.4230/LIPIcs.STACS.2021.58).

All original definitions, lemmas, theorems, and corollaries of the paper are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.lipics_stacs_2021_58`, building on `Mathlib` and `Cslib.Logic.PL` (`Literal`, `ClauseSet`, `CNF.Satisfiable`, `CNF.IsProof`). One minor omission of the weak-derivation superscript `w` in the statement of Theorem 24 is documented with a compiling counterexample and its sharp repaired form in [Formalization Notes](#formalization-notes); Corollary 25 and Theorem 1 hold literally as stated. Cited external background lower bounds (Theorem 13 by Torán, SAT 2013; Theorem 15 by Neuen and Schweitzer, STOC 2018) appear in the paper solely as motivation and are not used in any proof.

## Source & Attribution

- **Title**: *Resolution with Symmetry Rule Applied to Linear Equations*
- **Author(s)**: Pascal Schweitzer and Constantin Seebach
- **Copyright**: Copyright © Pascal Schweitzer and Constantin Seebach (retained under CC BY 4.0).
- **Source**: `lipics-stacs-2021-58`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2021.58; LIPIcs STACS 2021 (Vol. 187, Article No. 58, pp. 58:1–58:16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source publication. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.lipics_stacs_2021_58.Resolution` | Set-based resolution, literal renamings, SRC-I, SRC-II, soundness, and Lemmas 5–6 |
| `Papers.lipics_stacs_2021_58.GraphIso` | Colored graphs, individualization, isomorphism CNF `F(G₁, G₂)`, CFI gadgets/graphs, and multipede graphs `MP(G)` |
| `Papers.lipics_stacs_2021_58.LinearEqEncoding` | `𝔽_p` linear-equation CNF encoding `F(A, b) ∧ V`, duality (Lemma 16), sum resolution (Lemmas 17, 19, Theorem 20), and translation symmetries (Lemmas 21, 23, Corollary 22) |
| `Papers.lipics_stacs_2021_58.LinearEquations` | Exponent `λ(p)`, divide-and-conquer SRC-II theorem (Theorem 24 + counterexample to literal strong form), Corollary 25, Theorem 1, and mod-2 heterogeneous-width refinement |
| `Papers.lipics_stacs_2021_58.CFI` | Linear-sized SRC-I refutation of `F(X(G), X̃(G))` (Theorem 18) and `K₃` witness |
| `Papers.lipics_stacs_2021_58.Multipede` | Linear-sized SRC-II refutation of `F(MP(G)_{a_ω}, MP(G)_{b_ω})` (Theorem 26) and non-degenerate witnesses |

## Formalized Results

All declarations below live in `namespace Papers.lipics_stacs_2021_58`.

| Paper item | Lean declaration(s) | Module | Notes |
| :--- | :--- | :--- | :--- |
| Definition 2 (Resolution & weak derivations) | `SetClause`, `resolvent`, `IsResDerivation`, `ResDerivesIn`, `ResDerivesWeakIn`, `IsSubsumedBy` | `Resolution` | Soundness & bridge to `Cslib.Logic.PL.CNF.Satisfiable` |
| Definition 3 (Symmetries) | `LiteralRenaming`, `LiteralRenaming.IsSymmetry` | `Resolution` | Literal bijections commuting with negation |
| Definition 4 (SRC-I, SRC-II) | `IsSRCI`, `SRCIDerivesIn`, `IsSRCII`, `SRCIIDerivesIn`, `SRCIIDerivesWeakIn` | `Resolution` | Soundness `not_clauseSetSat_of_srciiDerivesIn_empty` |
| Lemma 5 (SRC-II composition) | `lemma_5a`, `lemma_5b`, `lemma_5c` | `Resolution` | Monotonicity, transitivity, and parallel union |
| Lemma 6 (Subsumption lifting) | `resDerivesWeakIn_of_isSubsumedBy`, `lemma_6a` | `Resolution` | Weak resolution under clause subsumption |
| Definitions 7–8 (Graph isomorphism CNF) | `ColoredGraph`, `ColoredIso`, `individualize`, `isoFormula`, `clauseSetSat_isoFormula_iff`, `isSymmetry_rightAutRenaming` | `GraphIso` | `F(G₁, G₂)` sat iff `G₁ ≅ G₂`; `Aut(G₂)` acts by symmetries |
| Definition 9 & Lemma 10 (CFI gadget & automorphisms) | `cfiGadget`, `cfiGadgetAutEquiv`, `lemma_10` | `GraphIso` | Even-parity flip automorphisms of `X_N` |
| Definitions 11–12 (CFI graphs) | `cfiGraph`, `twistedCfiGraph`, `cfiEulerAut`, `isEmpty_coloredIso_cfi_twisted` | `GraphIso` | `X(G) ≇ X̃(G)` for any graph `G` with at least one edge |
| Definition 14 (Multipedes) | `bipartiteSimpleGraph`, `bipartiteMatrix`, `multipedeGraph`, `multipedeAutEquiv`, `multipede_asymmetric_iff` | `GraphIso` | `Aut(MP(G)) ≃ ker(M(G))` over `𝔽₂` |
| Lemma 16 (Linear duality) | `lemma_16` | `LinearEqEncoding` | Unsat `A x = b` yields `w A = 0`, `w · b = 1` |
| Lemma 17 (Encoding faithfulness) | `sysFormula`, `valFormula`, `lemma_17` | `LinearEqEncoding` | `∃ x, A x = b ↔ F(A, b) ∧ V` satisfiable |
| Theorem 18 (CFI SRC-I refutation) | `theorem_18`, `theorem_18_triangle_witness` | `CFI` | Length `≤ 8 * \|F(X(G), X̃(G))\|` on graphs with an edge |
| Lemma 19 (Contradiction block) | `forbidFormula`, `lemma_19` | `LinearEqEncoding` | `Ω(θ) ∧ V ⊢_{(p^{\|θ\|+1} - p)/(p - 1)} ⊥` |
| Theorem 20 (Sum resolution) | `theorem_20`, `theorem_20_subset` | `LinearEqEncoding` | `F(a, b) ∧ F(a', b') ∧ V ⊢_{2(p^{\|θ\|} - 1)}^w F(a + a', b + b')` |
| Lemma 21 & Corollary 22 (Translation symmetries) | `shiftRenaming`, `lemma_21`, `corollary_22` | `LinearEqEncoding` | `Δ_d ∈ Sym(F(a, b)) ↔ a · d = 0` (Lemma 21); `A d = 0 → Δ_d ∈ Sym(F(A, b))` (Corollary 22) |
| Lemma 23 (Symmetry lifting from row sum) | `lemma_23` | `LinearEqEncoding` | If `Δ_d ∈ Sym(F(ΣA, Σb))`, `A d' = 0`, and `diag(ΣA) d' = diag(ΣA) d`, then `Δ_{d'} ∈ Sym(F(A, b))` and `Δ_{d'}(c) = Δ_d(c)` for all `c ∈ F(ΣA, Σb)` |
| Theorem 24 (Divide-and-conquer SRC-II) | `theorem_24`, `theorem_24_trans`, `theorem_24_literal_counterexample` | `LinearEquations` | Weak derivation in `⌊3 p^{L+1} m^{λ(p)}⌋ + \|H\|` steps (see note below) |
| Corollary 25 (Bounded-width refutation) | `corollary_25` | `LinearEquations` | `F(A, b) ∧ V ⊢_{⌊3 p^{L+1} m^{λ(p)}⌋ + 1}^{SRC-II} ⊥` |
| Theorem 1 (Polynomial SRC-II refutation) | `theorem_1`, `theorem_1_f3_witness` | `LinearEquations`, `Multipede` | `F(A, b) ∧ V ⊢_{3 p^{L+1} m^p + 1}^{SRC-II} ⊥` |
| Theorem 26 (Multipede SRC-II refutation) | `theorem_26`, `theorem_26_path_witness` | `Multipede` | Length `≤ 8 * \|F(MP(G)_{a_ω}, MP(G)_{b_ω})\|` for asymmetric `MP(G)` |

Non-degenerate unconditional witnesses verify joint satisfiability of the hypotheses of each main theorem: `theorem_18_triangle_witness` (`K₃`), `theorem_26_path_witness` (connected `2 + 2` bipartite path with invertible matrix `[[1, 0], [1, 1]]`), and `theorem_1_f3_witness` (3-equation, 2-variable width-2 inconsistent system over `𝔽₃`).

## Formalization Notes

### Weak derivation in Theorem 24 (Section 4.2, `paper.md:332`)

In the statement of Theorem 24 (`paper.md:332`), the paper writes the strong derivation relation `F(A, b) ∧ V ⊢_{O(m^{Θ(p)} p^{L+1}) + |H|}^{SRC-II} H` without the weak-derivation superscript `w`, whereas its proof explicitly uses weak derivations `⊢^w` and clause subsumption `⊑` in both Case 1 (`paper.md:345`, via Theorem 20) and Case 2 (`paper.md:364–376`, via `H_i ⊑ F(v^i A, v^i b)` and Lemma 5).

The literal non-weak statement does not hold in general: in `Papers.lipics_stacs_2021_58.theorem_24_literal_counterexample`, taking `p = 2`, `A = I₂`, `b = (1, 0)`, and the single clause `c = {¬ξ_{0,0}, ¬ξ_{1,0}} ∈ F(ΣA, Σb)` of the summed equation `x₀ + x₁ = 1`, we prove unconditionally under standard Lean axioms that `F(A, b) ∧ V` already contains the strictly stronger unit clause `{¬ξ_{0,0}} ⊊ c`, so `c` is weakly derived (subsumed in `0` steps) but cannot be derived *literally* by any SRC-II derivation of any length from `F(A, b) ∧ V`.

`Papers.lipics_stacs_2021_58.theorem_24` formalizes the sharp repaired statement using `SRCIIDerivesWeakIn` (`⊢^{SRC-II, w}`), matching the paper's proof with the explicit step bound `⌊3 p^{L+1} m^{λ(p)}⌋ + |H|` (`λ(p) = log 2 / log(p / (p - 1))`, `paper.md:334`, with `(p - 1) log 2 < λ(p) < p log 2` proved in `srciiExponent_bounds`). Since the empty clause `⊥ = ∅` has no proper subclause (`SRCIIDerivesWeakIn F n {∅} ↔ SRCIIDerivesIn F n {∅}`), both `corollary_25` (`paper.md:381`) and `theorem_1` (`paper.md:55`, explicit polynomial bound `3 p^{L+1} m^p + 1`) follow in their exact literal (non-weak) form.

### Proof strategy for Theorem 26 (Section 5, `paper.md:387`)

In the proof sketch of Theorem 26 (`paper.md:387`, `paper.md:433–437`), the paper introduces `F₁ = F(MP(G), MP(G))` and suggests deriving a unit clause before substituting `y_{a_ω, a_ω} = 0`, whereas symmetries of `F₁` need not preserve the individualized vertices `a_ω, b_ω` in `F₀ = F(MP(G)_{a_ω}, MP(G)_{b_ω})`. Our formalization proves the exact statement of Theorem 26 directly inside `F₀` by first eliminating `y_ω = 1` from the homogeneous system `M(G) y = 0` to obtain an inconsistent inhomogeneous mod-2 linear system `M' x = b'` on `W \ {ω}`, whose row-subsystem translation symmetries fix both `a_ω` and `b_ω` and lift directly to local symmetries of `F₀`. Combining this with the heterogeneous-width mod-2 variant `theorem_24_mod2_heterogeneous` gives the explicit linear bound `8 * |F₀|` without requiring connectedness of the underlying bipartite graph.

### Explicit bounds and totalization guards (`Lemma 10`, `Theorem 18`)

* **Lemma 10 (`paper.md:159`)**: `cfiGadgetAutEquiv` gives `ColoredAut (cfiGadget N) ≃ EvenSubset N` for any finite `N` (with decidable equality); `lemma_10` assumes `[Nonempty N]` to state `Nat.card (ColoredAut (cfiGadget N)) = 2 ^ (Fintype.card N - 1)` without natural-number subtraction underflow at `|N| = 0`.
* **Theorem 18 (`paper.md:234`)**: `theorem_18` proves the explicit linear refutation bound `8 * |F(X(G), X̃(G))|` for `O(|F(X(G), X̃(G))|)`.
