# Separating LREC from LFP (`arXiv:2107.05296v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Anuj Dawar and Felipe Ferreira Santos, *Separating LREC from
LFP* (`arXiv:2107.05296v1`), proving unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) that the Path Systems Problem (`PSP`) is definable in least
fixed-point logic (`FO(LFP)`, using `Cslib.Logic.FO.LFP`) yet not expressible in logarithmic
recursion logic with counting (`LREC_=`).

## Source & Attribution

- **Title**: *Separating LREC from LFP*
- **Author(s)**: Anuj Dawar, Felipe Ferreira Santos
- **Copyright**: Copyright © 2021 Anuj Dawar, Felipe Ferreira Santos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.05296v1 (`arXiv:2107.05296v1`, submitted 2021-07-12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

All declarations live in `namespace Papers.arxiv_2107_05296` and reuse upstream
`Cslib.Pebbling.BinaryTreeVertex` (`CslibFrontier.Computability.Pebbling.BinaryTree`) and
`Cslib.Logic.FO.LFP.Formula` (`CslibFrontier.Logics.FirstOrder.Operator.LeastFixedPoint`),
re-exported through `Papers/arxiv_2107_05296.lean`:

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `TreeClosure.lean` | §4 (`extender.tex:6-51`) | `TreeNode`, `IsClosed`, `closure`, `frontier`, `minHeight_closure` (Prop. 4.1), `setHeight_lt_card_frontier` (Prop. 4.2), `exists_minimallyEncloses_of_linearDependent` |
| `ConsistentOffset.lean` | §4 (`extender.tex:53-101`) | `IsClosedConsistent`, `ConsistentOn`, `IsFreeOver` (Def. 4.5), `isClosedConsistent_iff_encloses` (Prop. 4.3), `consistentOn_iff_encloses` (Prop. 4.4), `consistentOn_union_free` (Prop. 4.6) |
| `Extender.lean` | §4 (`extender.tex:107-168`) | `IsGrandchild`, `exists_consistent_sequence` (Prop. 4.7) |
| `Lrec.lean` | §2 (`preliminaries.tex:41-181`) | `encodeTuple`, `DirectedGraph`, `SemiGraph`, `chi`, `chiHat`, `LrecFormula` (§2 syntax), `pspLanguage`, `UpwardClosure`, `IsPositivePSP`, `pspLfpSentence_realize_iff` |
| `Game.lean` | §3.1 (`game.tex:49-198`) | `PartialInj`, `GraphMoveWins`, `LrecGameWins`, `LrecGame` (Def. 3.1), `ncard_quot_eq_of_equiv_classCard`, `lrec_realize_iff_of_gameWins` (Theorem 3.2) |
| `PspStructures.lean` | §3.2 (`game.tex:217-275`) | `pspInstanceStruct` (Def. 3.3), `upwardClosure_pspInstance_iff`, `isPositivePSP_pspInstance_iff`, `pspInstanceStructRaw_nonunique_upwardClosure`, `offsetBij`, `evalPspSentence_realize_iff` |
| `SemiGraphIso.lean` | §5 (`main-theorem.tex:1-106`) | `nullHeight`, `IsLiftSeq`, `IsQuotPartialIso`, `equiv_of_pow_equiv` (Prop. 5.1), `isQuotPartialIso_of_isLiftableSemiGraphIso` (Lemma 5.2), `IsFreeInClass`, `StronglyBoundsAt`, `exists_high_inDegree_of_not_mem_closure` (Prop. 5.3), `card_high_inDegree_ge_of_nullHeight_drop` (Lemma 5.4) |
| `MainGameHelpers.lean` | §5 (`main-theorem.tex:107-130`) | `counter_decay_le`, `consistentOn_extend_by_zero`, `zero_free_nodes_props` |
| `MainGame.lean` | §5 (`main-theorem.tex:107-130`) | `duplicator_wins_induction`, `duplicator_wins_pspInstance` (repaired Lemma 5.5) |
| `MainTheorem.lean` | §5 (`main-theorem.tex:107-152`) | `lem_main_game_literal_counterexample`, `psp_not_expressible_in_lrec` (Theorem 5.6), `psp_in_lfp_not_in_lrec`, non-vacuity witnesses |

## Formalization Notes

1. **Prime lower bound in Lemma 5.5 (`main-theorem.tex:108-114`, `arXiv:2107.05296v1`)**:
   The source states Lemma 5.5 under the hypothesis `p ≥ n ≥ k^3 (3q + 1)(k + 1)` and
   writes in the proof (`main-theorem.tex:129`) that `|V × F_p| ≤ p^2`, conflating the tree height
   `n` with the tree size `|V| = 2^{n+1} - 1`. Under the literal bound `p ≥ n`, the lemma does not
   hold: `Papers.arxiv_2107_05296.evalPspSentence q` is an explicit `LREC_=` sentence of constant
   rank `5` and iteration-degree `q` (using an AND-OR evaluation graph on `U × U` whose AND-nodes
   have in-degree `1` and whose OR-nodes have in-degree at most `2p`) that decides
   `IsPositivePSP` on `P(n, p, s, t)` whenever `(2p + 2)^n ≤ (|U| + 1)^q - 1`
   (`Papers.arxiv_2107_05296.evalPspSentence_realize_iff`). For `k = 6`, `q = 25`,
   `n = k^3 (3q + 1)(k + 1) = 114912`, and any prime `p ∈ (n, 2n]` (from Bertrand's postulate),
   this sentence separates `P(n, p, 0, 0)` from `P(n, p, 0, 1)`, yielding a compiling
   counterexample (`Papers.arxiv_2107_05296.lem_main_game_literal_counterexample`) under
   standard Lean axioms. Strengthening the prime bound to `p ≥ 2^{n+1}` restores `|U| + 1 < p^2`
   and makes the proof go through cleanly (`Papers.arxiv_2107_05296.duplicator_wins_pspInstance`),
   yielding Theorem 5.6 (`Papers.arxiv_2107_05296.psp_not_expressible_in_lrec`)
   unconditionally by choosing a prime `p ≥ 2^{n+1}` via `Nat.exists_infinite_primes`.

2. **Distinct children in Definition 3.3 (`game.tex:225-226`, `arXiv:2107.05296v1`)**:
   The symbolic display for `R` in Definition 3.3 writes
   `a + b = c ∧ E(w, u) ∧ E(w, v)` without explicitly writing `u ≠ v`, whereas the immediately
   following prose (`game.tex:231-235`) states that each tree vertex `v` has a unique value `a`
   in the upward closure (the sum of leaf values below `v`) and Section 4 (`extender.tex:6`)
   defines related triples as 3-element sets `{parent, child_0, child_1}`. Dropping `u ≠ v` allows
   a leaf `(l, a)` to combine with itself as `(w, 2a)`, breaking uniqueness of upward-closure
   values at the root; this is witnessed for `h = 1, p = 3` by
   `Papers.arxiv_2107_05296.pspInstanceStructRaw_nonunique_upwardClosure`. In
   `Papers.arxiv_2107_05296.pspInstanceStruct`, `u ≠ v` is included in `R`, matching the
   intended semantics and establishing `upwardClosure_pspInstance_iff` and
   `isPositivePSP_pspInstance_iff`.

3. **Proof refinements in Proposition 4.7 (`extender.tex:116-143`) and Lemma 5.4 (`main-theorem.tex:71-105`)**:
   In Proposition 4.7, restricting the auxiliary set `H_i` to even-height nodes whose
   grandparent subtree intersects `Y_j ∪ X` ensures no two siblings belong to `H_i` and avoids
   parity collisions in the minimal-enclosing-set contradiction. In Lemma 5.4, the ancestor
   chain in the source's intermediate claim is replaced by a backward height-tracking walk with
   disjoint height intervals `[height(w_m) - (k - 2), height(w_m) + (k - 2)]`, proving the lemma
   under the weaker bound `|β| + 2ce ≤ k` (`k ≥ 2`) without requiring an ancestor relationship
   between sampled nodes.
