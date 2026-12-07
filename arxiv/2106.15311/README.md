# A Set Automaton to Locate All Pattern Matches in a Term (`arXiv:2106.15311v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the set automaton construction, validity, termination, evaluation tree
bijection, and soundness and completeness theorems from Rick Erkens and Jan Friso Groote, *"A
Set Automaton to Locate All Pattern Matches in a Term"* (`arXiv:2106.15311v1`). All formalized
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *A Set Automaton to Locate All Pattern Matches in a Term*
- **Author(s)**: Rick Erkens, Jan Friso Groote
- **Copyright**: Copyright © 2021 Rick Erkens, Jan Friso Groote (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.15311v1 (`arXiv:2106.15311v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Carriers

- **Terms and signatures** are modeled directly on Mathlib's `FirstOrder.Language` and
  `FirstOrder.Language.Term` (`OpenTerm L := L.Term PUnit`, `ClosedTerm L := L.Term PEmpty`,
  `FunSym L := Σ n, L.Functions n`), avoiding duplicate term datatypes.
- **Position greatest common prefix** builds on `TauCeti.Data.List.CommonPrefix`
  (`List.commonPrefixLength`) to equip `Position` (`List ℕ+`) with Mathlib's `SemilatticeSup`
  and `OrderTop` instances under the prefix-reversed order `p ≤ q ↔ ∃ q', p = q.q'`.
- **Dependency closure** uses Mathlib's `Relation.TransGen` (`Mathlib.Logic.Relation`).
- **Scope**: Every formal mathematical definition, proposition, lemma, corollary, and theorem in
  Sections 2–6 of `arXiv:2106.15311v1` is formalized and proved, together with the structural
  complexity identities `|N| = |𝒟(t)|` and `|L(s)| ≤ d` from Section 7 and concrete
  verifications of the Section 3 and Section 4–6 running examples. The empirical mCRL2 benchmark
  table and heuristic size observations in Section 7 (Table 1 and lines 1024–1055) are
  experimental measurements rather than formal theorems and are outside formal proof scope.

## Modules

- `Papers/arxiv_2106_15311.lean` — top-level re-export module.
- `Papers/arxiv_2106_15311/Position.lean` — term positions `Position`, prefix-reversed
  join-semilattice `SemilatticeSup Position`, `gcp`, and Proposition `prop:positions`.
- `Papers/arxiv_2106_15311/Term.lean` — signatures, open/closed terms, patterns, `termDomain`,
  `subterm?`, `subpatterns`, and `Pattern.MatchesAt`.
- `Papers/arxiv_2106_15311/Automaton.lean` — match obligations/announcements/goals,
  `SetAutomaton`, `initState`, `reduceEntries`, `deriv`, `DirectDep`, `DepRel`, `depClasses`,
  `gcpGoals`, `liftState`, `stepDelta`, `stepEta`, `IsValidLabeling`, and `ReachableState`.
- `Papers/arxiv_2106_15311/Validity.lean` — Proposition `prop:matchobligations`, Lemma
  `lem:rootgoal`, root-goal corollary, Lemma `lem:positionbound`, finiteness of reachable
  states, `constructedAutomaton`, Proposition `prop:allfresh`, and the Section 7 depth bound.
- `Papers/arxiv_2106_15311/Correctness.lean` — evaluation trees `ET_M(t)`, work sets `𝒲`,
  Lemma `lem:orderingisomorphism`, finite-tree and bijection (`cor:bijection`) corollaries,
  `evalM`, Equation `eq:treetraversal`, repaired `HistoryRespects` (`lem:history`), Lemma
  `lem:followthemo`, and Theorem (Correctness).
- `Papers/arxiv_2106_15311/Examples.lean` — Section 3 associativity example, Example
  `ex:bigboy` / `ex:evaltree`, joint non-vacuity witness, and sharpness counterexamples for the
  formalization notes below.

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2106_15311.*`) |
| :--- | :--- |
| Section 2: Signature, terms, patterns, `𝒟`, `sub`, matching (`L301–347`) | `FunSym`, `OpenTerm`, `ClosedTerm`, `Pattern`, `termDomain`, `subterm?`, `Pattern.subpatterns`, `Pattern.MatchesAt` |
| Section 4: `MO`, `MA`, `SetAutomaton`, `s₀`, `reduce`, `deriv`, `~_X`, `gcp`, `lift`, `δ`, `η`, `L` (`L433–685`) | `MatchObligation`, `MatchAnnouncement`, `MatchGoal`, `SetAutomaton`, `initState`, `reduceEntries`, `deriv`, `DirectDep`, `DepRel`, `depClasses`, `gcpGoals`, `liftState`, `stepDelta`, `stepEta`, `IsValidLabeling` |
| Section 5 Definition: Position join-semilattice (`L702–715`) | `Position`, `Position.instPartialOrder`, `Position.instSemilatticeSup`, `Position.gcp`, `Position.Comparable` |
| Proposition `prop:positions` (`L717–730`) | `Position.append_le_append_left_iff`, `Position.not_le_append_singleton`, `Position.comparable_of_le_of_le`, `Position.sup_eq_left_or_right_of_comparable`, `Position.gcp_union` |
| Section 5: Reachable states (`L732–736`) | `ReachableState` |
| Proposition `prop:matchobligations` (`L739–746`) | `reachable_obligation_le_announcement`, `reachable_posMO_incomparable`, `reachable_deriv_posMO_incomparable` |
| Lemma `lem:rootgoal` (`L755–760`) | `exists_goal_gcp_mem_depClass` |
| Section 5 Corollary: Root goal (`L773–775`) | `reachable_hasRootGoal` |
| Lemma `lem:positionbound` (`L785–790`) | `reachable_posMO_subset_reachablePositions`, `reachable_posMO_subset_insert_root_reachablePositions` |
| Section 5 Corollary: Finitely many states (`L796–798`) | `finite_reachableStates`, `constructedAutomaton` |
| Section 6.1 Definition: Evaluation tree `ET_M(t)` (`L823–836`) | `EvalTreeNode`, `EvalTreeEdge`, `EvalTreePath`, `evalTreeSuc` |
| Section 6.1 Definition: Work set `𝒲` (`L853–859`) | `workSet`, `workSet_root` |
| Lemma `lem:orderingisomorphism` (`L866–881`) | `evalTree_decreasing`, `evalTree_splitting`, `evalTree_hierarchy` |
| Section 6.1 Corollary: Finite tree (`L886–888`) | `evalTree_finite`, `evalTree_acyclic`, `evalTree_unique_path_from_root` |
| Corollary `cor:bijection` (`L889–892`) | `evalTree_phi_bijective` |
| Section 6.2 Definition: `eval_M` & Eq. `eq:treetraversal` (`L902–915`) | `evalM`, `evalM_eq`, `evalM_root_eq_biUnion_nodes` |
| Theorem (Correctness) (`L918–923`) | `evalM_correctness`, `evalM_correctness_set`, `evalM_sound`, `evalM_complete` |
| Section 6.2 Definition & Lemma `lem:history` (`L938–951`) | `HistoryRespects`, `evalTreeNode_historyRespects` (see Formalization Notes) |
| Proposition `prop:allfresh` (`L958–961`) | `reachable_allFresh` |
| Lemma `lem:followthemo` (`L969–974`) | `follow_the_mo` |
| Section 7: Node-count & label-depth bounds (`L1010–1015`) | `evalTreeNodesFinset_card_eq_termDomain_card`, `reachable_label_length_le_maxPatternDepth` |
| Section 3 & Examples `ex:bigboy` / `ex:evaltree` | `assocExample_matches`, `bigboyExample_matches`, `constructedAutomaton_nonvacuity` |

## Formalization Notes

1. **History invariant in Section 6.2 (`main.tex:938–944`, Lemma `lem:history` at `main.tex:948–951`, `arXiv:2106.15311v1`)**:
   The source definition states that the history of an evaluation tree node `(s, p)` respects `t`
   when for all goals `mo → ℓ@q ∈ s` and non-wildcard `r ∈ 𝒟(ℓ)`, *"if there is some
   `r' ∈ pos(mo)` with `r ≰ r'` then `hd(t[p.r]) = hd(ℓ[r])`"*. Literally stated, this condition
   does not hold at reachable evaluation tree nodes for two independent reasons:
   - The quantifier over pending obligation positions `r' ∈ pos(mo)` must be universal
     (`∀ r' ∈ pos(mo)`) rather than existential (`∃ r' ∈ pos(mo)`). Even for a root goal
     (`q = ε`), a multi-position obligation such as `{a@1, b@2} → f(a, b)@ε` has `1 ≰ 2` while
     position `1` is still pending and uninspected. This is witnessed by
     `Papers.arxiv_2106_15311.literal_historyRespects_counterexample_quantifier` on
     `𝓛 = {f(a, b)}` and `t = f(c, d)`.
   - For non-root goals (`q ≠ ε`), the position inside `ℓ` must be offset by the announcement
     position `q`: the pending condition is `∀ r' ∈ pos(mo), ¬ (q.r ≤ r')` and the inspected
     term position is `p.q.r` (rather than `p.r`). Even after changing `∃ r'` to `∀ r'`, the
     unshifted condition fails on the fresh non-root goal `a@1 → a@1` at `(s₁, ε)` for
     `𝓛 = {f(a, g(ω)), a}` and `t = f(a, g(a))`, as witnessed by
     `Papers.arxiv_2106_15311.literal_historyRespects_counterexample_prefix`.
   - With both adjustments (`Papers.arxiv_2106_15311.HistoryRespects`), Lemma `lem:history`
     holds for all evaluation tree nodes (`Papers.arxiv_2106_15311.evalTreeNode_historyRespects`)
     and directly yields the soundness direction of Theorem (Correctness)
     (`Papers.arxiv_2106_15311.evalM_sound`, `Papers.arxiv_2106_15311.evalM_correctness`).

2. **Constants-only signatures in Lemma `lem:positionbound` (`main.tex:785–790`, `arXiv:2106.15311v1`)**:
   In Lemma `lem:positionbound`, the set of reachable positions is defined as
   `ℛ = {p ∈ ℙ | ∃ q ∈ 𝒟(𝓛), r ∈ ℙ, 1 ≤ i ≤ N : r.p = q.i}`, where `N` is the largest arity in
   `𝔽`. When `𝔽` contains only constants (`N = 0`), no `i` satisfies `1 ≤ i ≤ 0`, so `ℛ = ∅`,
   whereas `ε ∈ pos_MO(s₀)`. This edge case is witnessed by
   `Papers.arxiv_2106_15311.literal_positionBound_counterexample_constantsOnly`. The exact
   inclusion `pos_MO(s) ⊆ ℛ` holds whenever `0 < maxArity L`
   (`Papers.arxiv_2106_15311.reachable_posMO_subset_reachablePositions`), while the sharpened
   bound `pos_MO(s) ⊆ {ε} ∪ ℛ` holds unconditionally for all finite signatures
   (`Papers.arxiv_2106_15311.reachable_posMO_subset_insert_root_reachablePositions`) and
   establishes finiteness of reachable states (`Papers.arxiv_2106_15311.finite_reachableStates`)
   without any arity restriction.

3. **Minor notation clarifications**:
   - In the inductive definition of `ET_M(t)` (`main.tex:832–833`), the successor node created
     from `(s, p) ∈ N` and `(s', p') ∈ δ(s, f)` is `(s', p.p') ∈ N` (the source prints `(s', p')`
     at line 833 right after writing `(s, p) → (s', p.p')` at line 832, and uses `(s', p.p')`
     throughout the remainder of Section 6).
   - In Proposition `prop:positions`, item 5 (`main.tex:728`), `P` and `Q` are assumed finite and
     non-empty, matching the domain of `gcp` from the preceding definition (`main.tex:708–712`).
   - In the proof of Lemma `lem:orderingisomorphism`, item 3 (`main.tex:1257–1258`), preserving
     every position `r ∈ pos_MO(s) \ {L(s)}` in `deriv(s, f)` relies on Proposition
     `prop:allfresh` (via the surviving fresh goal `ℓ₀@r → ℓ₀@r` for some `ℓ₀ ∈ 𝓛`), since an
     arbitrary goal containing both `ℓ@r` and a mismatching pair at `L(s)` is discarded by
     `deriv`.
