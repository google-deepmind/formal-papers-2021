# A logical framework with a graph meta-language (`arXiv:2106.13843`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, combinator languages, expressivity
embedding, and graph proof representation in *A logical framework with a graph meta-language*
(`arXiv:2106.13843`, LFMTP 2021) by Bruno Cuconato, Jefferson de Barros Santos, and Edward
Hermann Haeusler.

## Source & Attribution

- **Title**: *A logical framework with a graph meta-language*
- **Author(s)**: Bruno Cuconato, Jefferson de Barros Santos, Edward Hermann Haeusler
- **Copyright**: Copyright © 2021 Bruno Cuconato, Jefferson de Barros Santos, Edward Hermann Haeusler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.13843 (`arXiv:2106.13843v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source preprint (`arXiv:2106.13843`) presents the design of the graph-based logical
framework GLF. This formalization covers all formal mathematical structures, definitions,
combinator specifications, expressivity claims, and proof-tree/graph constructions appearing in
the compiled paper (`main.tex:1-434`), proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on canonical upstream carriers from `Mathlib`,
`Cslib` (`Cslib.Logic.PL.Proposition`, `Cslib.Logic.PL.NaturalDeduction.Derivation`), and
`CslibFrontier` (`Cslib.Multidigraph.toDigraph`, `Cslib.Multidigraph.Arc`). Engineering and
user-interface architecture descriptions (Haskell library, HTTP/web UI, Cypher database drivers,
and Section 3–4 related/future work prose) are non-mathematical system descriptions outside
formalization scope.

## Modules & Source Correspondence

All declarations live in `namespace Papers.arxiv_2106_13843` and are re-exported by
`Papers/arxiv_2106_13843.lean`.

| Source item (`arXiv:2106.13843`) | Module | Key Lean declarations |
| :--- | :--- | :--- |
| §2.2 Labeled property graph model (`main.tex:182-196`) | `LabeledPropertyGraph.lean` | `Property`, `LabeledPropertyGraph`, `LabeledPropertyGraph.toDigraph`, `LabeledPropertyGraph.IsAcyclic`, `LabeledPropertyGraph.ofDigraph`, `LabeledPropertyGraph.ofDigraph_toDigraph`, `LabeledPropertyGraph.ofSimpleGraph_toDigraph_adj`, `LabeledPropertyGraph.Hom.isAcyclic_of_codomain`, `LabeledPropertyGraph.exampleFormulaLPG_nondegenerate` |
| §2.3 Def. 2.3.1 Relative formula reference (`main.tex:251-277`) | `RelativeFormulaRef.lean` | `IsSubformula`, `subformulas`, `propSize`, `RelativeFormulaRef`, `identityRef`, `subOf`, `superOf`, `bothRef`, `andRef`, `thatRef`, `andRef_identityRef_left`, `andRef_identityRef_right`, `andRef_assoc`, `bothRef_comm`, `bothRef_assoc`, `bothRef_self`, `thatRef_idem`, `andRef_thatRef_thatRef`, `andRef_subOf_subOf`, `andRef_superOf_superOf`, `bothRef_subOf_superOf` |
| §2.3 Concrete DSL & Figure 2 `→I` rule (`main.tex:279-312`) | `RelativeFormulaRef.lean` | `Connective`, `principalConnective`, `OperandIdx`, `operandAt`, `identityOp`, `subOfOperand`, `superOfOperand`, `argRef`, `BranchSpec`, `RuleSpec`, `RuleSpec.AppliesTo`, `impIntroRuleSpec`, `impIntroRuleSpec_applies_iff`, `impIntroRuleSpec_subformulas`, `impIntroRuleSpec_sound`, `impIntroRuleSpec_nondegenerate_witness` |
| §2.3 Proof tactic combinators (`main.tex:228-244`) | `TacticLanguage.lean` | `TacticSem`, `trySem`, `andThenSem`, `manySem`, `someSem`, `orElseSem`, `Tactic`, `Tactic.some`, `Tactic.paperOrElse`, `RuleEngine`, `RuleEngine.eval`, `trySem_nonempty`, `manySem_nonempty_of_wf`, `andThenSem_manySem_eq_someSem`, `RuleEngine.eval_some`, `RuleEngine.eval_isSound`, `ndBackwardEngine_isSound`, `paperOrElse_ne_orElse_nd_counterexample` |
| Abstract classical/intuitionistic reuse (`main.tex:62`) & §2.3 Minimal implicational embedding (`main.tex:223-225`) | `MinimalEmbedding.lean` | `ipl_derivable_implies_cpl`, `ipl_nd1_derivable_implies_cpl`, `ImpFormula`, `MinImpDerivation`, `MinImpDerivation.toPLDerivation`, `NDRule`, `NDRule.WithinUniverse`, `SysDeriv`, `impChain`, `encodeRule`, `kripkeSat`, `minImp_kripke_sound`, `sysDeriv_iff_minImp`, `subformulaND_embedding_witness` |
| §2.4 Formula DAGs & Proof graphs (`main.tex:319-340`), Figure 3 (`main.tex:394-422`) | `ProofGraph.lean` | `SubformulaClosed`, `FormulaEdge`, `formulaDAG`, `formulaDAG_isAcyclic`, `formulaDAG_inEdges_empty_iff`, `formulaDAG_node_eq_of_labels_and_inEdges`, `DedNode`, `ProofEdge`, `proofGraphOfDerivation`, `proofGraph_isAcyclic`, `proofGraph_unique_derives_edge`, `proofGraph_premise_count`, `proofGraph_root_derives`, `fig3Formula`, `fig3Derivation`, `fig3_derivable_ipl`, `fig3_derivable_cpl`, `fig3_subformula_sharing`, `fig3_impE_node_spec` |

## Formalization Notes

### Clarified semantics of `OrElse` (§2.3, `main.tex:243`, `arXiv:2106.13843`)

In Section 2.3 (*Proof tactic specification language*, `main.tex:243`), the source preprint
writes the derived combinator equation

$$\texttt{OrElse}(t_1, t_2) \equiv \texttt{AndThen}(\texttt{Try}(t_1), t_2)$$

with the intended specification: *"attempts to apply $t_1$, and if that fails, applies $t_2$."*
Because `Try(t₁)` returns the resulting state(s) of `t₁` whenever `t₁` succeeds (`main.tex:237`)
and `AndThen(Try(t₁), t₂)` then feeds those resulting state(s) into `t₂` (`main.tex:238`),
`AndThen(Try(t₁), t₂)` still executes `t₂` even after `t₁` succeeds. In particular, whenever
`t₁` succeeds on a proof state `s` and `t₂` fails on the resulting state `s₁`,
`AndThen(Try(t₁), t₂)` fails (`∅`), whereas the intended `OrElse(t₁, t₂)` succeeds with `{s₁}`
without running `t₂`.

- **Exact agreement criterion:** `Papers.arxiv_2106_13843.andThenSem_trySem_eq_orElseSem_iff`
  and `Papers.arxiv_2106_13843.andThenSem_trySem_eq_orElseSem_of_empty` characterize precisely
  when the two semantics agree (always when `t₁` fails on `s`, and when `t₁` succeeds iff `t₂`
  reproduces `t₁ s`).
- **Compiled counterexample:** `Papers.arxiv_2106_13843.paperOrElse_ne_orElse_nd_counterexample`
  exhibits a concrete counterexample on the sound backward Natural Deduction rule engine
  `ndBackwardEngine ℕ` (certified sound in `ndBackwardEngine_isSound`), with goal
  `[∅ ⊢ (.atom 0 → .atom 1)]`, `t₁ = Atomic(impIntro)`, and `t₂ = Atomic(andIntro)`, proving
  `eng.eval (Tactic.paperOrElse t₁ t₂) s₀ = ∅` while `eng.eval (.orElse t₁ t₂) s₀ = {s₁}`.
- **Repair:** `Tactic.orElse` (`orElseSem`) is formalized directly as a primitive combinator
  satisfying the intended fallback specification, and `RuleEngine.eval_isSound` proves that all
  tactic combinators (including `Some(t) ≡ AndThen(t, Many(t))`, verified exact in
  `andThenSem_manySem_eq_someSem` / `RuleEngine.eval_some`, and repaired `OrElse`) preserve
  backward derivability soundness.
