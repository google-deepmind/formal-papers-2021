# Formalization of *An Upper Bound for Provenance in $\mathcal{ELH}^r$* (`arXiv:2108.12774`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rafael Peñaloza, *"An Upper Bound for Provenance in $\mathcal{ELH}^r$"*
(`arXiv:2108.12774`). Every theorem, definition, worked example, and appendix construction from the
compiled source is formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2108_12774`, reusing Mathlib
automata/languages (`NFA`, `Language`) and `CslibFrontier` multi-tape Turing-machine complexity
classes (`Cslib.Complexity.P`, `Cslib.Complexity.NP`, `Cslib.Complexity.PolyTimeReducible`).

## Source & Attribution

- **Title**: *An Upper Bound for Provenance in ELHr*
- **Author(s)**: Rafael Peñaloza
- **Copyright**: Copyright © 2021 Rafael Peñaloza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.12774 (`arXiv:2108.12774v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2108_12774.lean`: public export barrel for the package.
- `Papers/arxiv_2108_12774/Defs.lean`: commutative Trio monomials (`TrioMonomial`, `TrioEquiv`),
  non-commutative left-absorbing monomials (`LeftAbsorbMonomial`, `LeftAbsorbEquiv`), annotated
  $\mathcal{ELH}^r$ syntax, normalized TBoxes, and provenance entailment (`Entails`, `NormEntails`,
  `EntailsLA`, `NormEntailsLA`).
- `Papers/arxiv_2108_12774/Normalization.lean`: structural normalization (`normalizeTBox`) and
  exact provenance preservation (`normEntails_normalizeTBox_iff`,
  `normEntailsLA_normalizeTBox_iff`).
- `Papers/arxiv_2108_12774/WTA.lean`: $k$-ary weighted tree automata (`KTree`, `KRun`, `WTA`), run
  weights, behaviour, fixpoint iteration (`WTA.behaviour_eq_iSup_wtIter`), and polynomial-depth
  convergence under Trio and left-absorbing equivalences (`WTA.wtIter_trioEquiv_stateWeight`,
  `WTA.wtIter_leftAbsorbEquiv_stateWeight`).
- `Papers/arxiv_2108_12774/ARA.lean`: acyclic recursive automata (Definitions 1–3: `ARA`,
  `ARA.ValidRun`, `ARA.SuccessfulRun`, `ARA.language`), polynomial-size WTA-to-ARA translation
  (`WTA.toARA`, `WTA.toARA_language`, `WTA.toARA_size_le`), and the $(k + 1)$-state ordering NFA
  `orderNFA` (Equation (1), `mem_orderNFA_accepts_iff`).
- `Papers/arxiv_2108_12774/WeightedAutomaton.lean`: Table 1 automaton `elhrWTA`, Theorems 1–3
  (`thm_aut_prov`, `thm_behaviour`, `thm_ARAcorrect`), and polynomial ARA size bound
  (`elhrARA_size_poly`).
- `Papers/arxiv_2108_12774/Section4Examples.lean`: Examples 1–2 (`example1TBox`) and formal
  witnesses for the literal-text clarifications documented in `## Formalization Notes`.
- `Papers/arxiv_2108_12774/NonCommutative.lean`: 4-tag WTA `elhrWTALA` (`Tag4`, `LAState`,
  `LARule`), polynomial-size ARA `elhrARALA`, and exact soundness/completeness
  (`thm_aut_prov_LA`, `thm_ARAcorrect_LA`, `elhrARALA_size_poly`).
- `Papers/arxiv_2108_12774/Section5Examples.lean`: Example 3 (`example3TBox`) and formal witnesses
  for multiplication order and prefix absorption in the non-commutative left-absorbing semiring.
- `Papers/arxiv_2108_12774/ComplexityEncodings.lean`: binary encodings, decision problems
  (`CommProvenance`, `CommProvenanceNorm`, `LAProvenance`, `LAProvenanceNorm`, `LAProvenanceMon`),
  and polynomial-time normalization reductions (`computableInPolyTime_normalizeQuery`,
  `polyTimeReducible_commProvenance`, `polyTimeReducible_laProvenance`,
  `polyTimeReducible_laProvenanceMon`).
- `Papers/arxiv_2108_12774/ComplexityComm.lean`: **Theorem 4** (`thm_commProvenanceNorm_mem_NP`,
  `thm_commProvenance_mem_NP`).
- `Papers/arxiv_2108_12774/ComplexityLA.lean`: **Theorem 5** (`thm_laProvenanceNorm_mem_P`,
  `thm_laProvenance_mem_P`, `thm_laProvenanceMon_mem_P`).
- `Papers/arxiv_2108_12774/Appendix.lean`: Appendix A.1 ARA succinctness (`expARA`, `expARA_size`,
  `expARA_language`, `nfa_exp_card_ge`) and Appendix A.2 exponential provenance monomial lower
  bound (`minecraftSwordTBox`, `minecraftSword_monomials_card`,
  `minecraftSword_ARA_monomials_card`).

## Mapping from Source Paper to Lean Declarations

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2108_12774.*`) |
| :--- | :--- |
| Section 2 (`main.tex:683-793`): Trio / left-absorbing semirings, $\mathcal{ELH}^r$ provenance semantics, normal form | `TrioMonomial`, `LeftAbsorbMonomial`, `AnnotatedInterp`, `Entails`, `EntailsLA`, `normalizeTBox`, `normEntails_normalizeTBox_iff`, `normEntailsLA_normalizeTBox_iff` |
| Section 3.1 (`main.tex:799-822`): Weighted tree automata | `KTree`, `KRun`, `WTA`, `WTA.runWeight`, `WTA.behaviour` |
| Section 3.2 (`main.tex:823-902`): Definitions 1–3 (ARA, valid run, successful run) | `ARA`, `ARA.size`, `ARA.ValidRun`, `ARA.SuccessfulRun`, `ARA.language` |
| Section 4, Table 1 (`main.tex:934-961`): 5-ary WTA for $\mathcal{ELH}^r$ | `CommState`, `Table1Rule`, `elhrWTA` |
| Section 4, Example 1 (`main.tex:964-977`) | `example1TBox`, `example1_entails_AD_wuv`, `example1_entails_AB_xvy`, `example1_entails_AD_xvywu` |
| **Theorem 1** (`thm:aut:prov`, `main.tex:994-1000`) | `thm_aut_prov` |
| **Theorem 2** (`thm:behaviour`, `main.tex:1028-1031`) | `WTA.behaviour_eq_iSup_wtIter`, `thm_behaviour` |
| Definition 4 (`main.tex:1046-1052`): $\mathbb{S}$-equivalence | `TrioEquiv`, `LeftAbsorbEquiv` |
| **Theorem 3** (`thm:ARAcorrect`, `main.tex:1084-1088`) | `elhrARA`, `elhrARA_language_trioEquiv`, `thm_ARAcorrect`, `elhrARA_size_poly` |
| Section 5, Example 2 & Equation (1) (`main.tex:1089-1155`) | `example1_not_entails_AB_v`, `orderNFA`, `mem_orderNFA_accepts_iff` |
| **Theorem 4** (`main.tex:1159-1161`): Commutative Trio provenance is in $\mathrm{NP}$ | `CommProvenance`, `CommProvenanceNorm`, `thm_commProvenanceNorm_mem_NP`, `thm_commProvenance_mem_NP` |
| Section 6, Example 3 (`main.tex:1175-1187`) | `example3TBox`, `example3_entails_mn`, `example3_not_entails_nm` |
| **Theorem 5** (`main.tex:1195-1197`): Non-commutative left-absorbing provenance is in $\mathrm{P}$ | `elhrWTALA`, `thm_aut_prov_LA`, `elhrARALA`, `thm_ARAcorrect_LA`, `LAProvenance`, `LAProvenanceNorm`, `LAProvenanceMon`, `thm_laProvenanceNorm_mem_P`, `thm_laProvenance_mem_P`, `thm_laProvenanceMon_mem_P` |
| Appendix A.1 (`app:succ`, `main.tex:1233-1282`): ARA succinctness | `expARA`, `expARA_size`, `expARA_language`, `nfa_replicate_card_ge`, `nfa_exp_card_ge` |
| Appendix A.2 (`app:computation`, `main.tex:1283-1315`): Exponentially many monomials | `minecraftSwordTBox`, `minecraftSwordTBox_length`, `minecraftSword_entails_iff`, `minecraftSword_monomials_card`, `minecraftSword_ARA_monomials_card` |

## Formalization Notes

During formalization of `arXiv:2108.12774` (`main.tex`), four
localized edge cases in the source definitions and automaton presentation required minor,
truth-preserving refinements to obtain sound and complete machine-checked proofs for Theorems 1–5.
For each item, the formalization includes a compiling witness under standard Lean axioms showing
why the literal reading fails and proves the full downstream results under the repaired
formulation.

1. **Tautological exit weights (`main.tex:930, 1004, 1104-1111`).**
   Under the semantics $\top^{\mathcal{I}} = \Delta^{\mathcal{I}} \times \{1^{\mathcal{I}}\}$
   (`main.tex:753`), assigning exit weight $\{\varepsilon\}$ to states of the form $A \sqsubseteq \top$
   (`IsTautStateLiteral`, `elhrWTALiteral`) permits spurious derivations in which $A \sqsubseteq \top$
   is combined with axioms such as $\top \sqsubseteq B$ or $\exists r.\top \sqsubseteq B$ without
   witnessing the premise's monomial. This is witnessed by
   `Papers.arxiv_2108_12774.literal_exitWeight_unsound` (and specifically for the Example 1 TBox
   by `Papers.arxiv_2108_12774.example1_not_entails_AB_v`, where $v$ is not entailed for
   $A \sqsubseteq B$ despite appearing in Table 2). Restricting tautological exit weights to
   reflexive inclusions $X \sqsubseteq X$, $r \sqsubseteq r$, and $\square$ (`IsTautState`,
   `elhrWTA`) yields exact soundness and completeness in `thm_aut_prov`, `thm_behaviour`, and
   `thm_ARAcorrect`.

2. **Non-emptiness condition in Theorem 1 (`main.tex:996`).**
   The statement of Theorem 1 writes $\mathrm{wt}(\rho) \neq \{\varepsilon\}$, which would exclude
   valid zero-variable runs for tautologies such as $A \sqsubseteq A$ whose run weight is
   $\{\varepsilon\}$ (`Papers.arxiv_2108_12774.literal_thm1_ne_eps_counterexample`). The intended
   condition is that the run weight is non-empty ($w \in \mathrm{wt}(\rho)$), under which
   `Papers.arxiv_2108_12774.thm_aut_prov` holds for all normalized TBoxes and monomials.

3. **Symmetry of Table 1 Rule 8 (`main.tex:948`).**
   In Table 1, Rule 8 is written only for the right conjunct $A \sqcap B \sqsubseteq C$ with premise
   $\top \sqsubseteq B$ (`Table1Rule false`, `elhrWTAAsym`). Without the unsound exit weight on
   $A \sqsubseteq \top$, this asymmetric rule omits symmetric derivations where the left conjunct
   is satisfied by $\top$ (`Papers.arxiv_2108_12774.literal_rule8_asymmetric_incomplete`).
   Including both symmetric forms (`Table1Rule true`, `elhrWTA`) restores completeness.

4. **Multiplication order and prefix absorption in the non-commutative left-absorbing case
   (`main.tex:774-777, 1175-1197`).**
   - In the annotated axiom satisfaction semantics (`main.tex:774-777`), multiplying the axiom
     provenance on the left (`AnnotatedInterp.SatisfiesLeft`, `EntailsLALeft`) reverses the
     variable order of Example 3 (`main.tex:1175-1187`), yielding $nm$ instead of $mn$
     (`Papers.arxiv_2108_12774.literal_leftMul_reverses_example3`). Multiplying on the right
     (`AnnotatedInterp.Satisfies`, `EntailsLA`) matches Example 3 (`example3_entails_mn`,
     `example3_not_entails_nm`).
   - In the non-commutative left-absorbing semiring ($xyx = xy$), an initial factor $k$ can absorb
     a subsequent occurrence of $k$ produced by a nested existential/conjunctive sub-derivation
     ($k(ukv)w = kuvw$; witnessed by
     `Papers.arxiv_2108_12774.noncomm_prefix_absorption_example`). Because Table 1's direct
     TBox-inclusion states do not track whether a derivation carries the initial marker $k$,
     `NonCommutative.lean` formalizes a 4-tag WTA `elhrWTALA` (`Tag4`, quadratic state space
     `card_laState_le`) and polynomial-size ARA `elhrARALA` (`elhrARALA_size_poly`), proving exact
     characterizations (`thm_aut_prov_LA`, `thm_ARAcorrect_LA`) and membership in `P` for Theorem 5
     (`thm_laProvenanceNorm_mem_P`, `thm_laProvenance_mem_P`, `thm_laProvenanceMon_mem_P`).
