# Formalization of *A Framework for Intuitionistic Grammar Logics* (`arXiv:2110.00798`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Framework for Intuitionistic Grammar Logics*
- **Author(s)**: Tim S. Lyon
- **Copyright**: Copyright © 2021 the author (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2110.00798> (`arXiv:2110.00798v1`, submitted `2021-10-02`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>, legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source paper and this adapted formalization are provided
  without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2110_00798.lean`,
  `Papers/arxiv_2110_00798/*.lean`, and `Papers/arxiv_2110_00798/README.md`) is an AI-generated
  adaptation translating and verifying the definitions, lemmas, theorems, and remarks of the
  preprint in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No
  endorsement by or affiliation with the original author or copyright holders is implied.

## Mathematical Scope

- **Scope**: Formalizes every compiled mathematical definition, lemma, theorem, figure
  correspondence, and remark across Sections 1–4 of the paper (`Main.tex`, covering `body-1.tex`
  and `body-2.tex`).
- **Generality**: Lindenbaum's saturation lemma and strong completeness are proved via Zorn's
  lemma for arbitrary converse alphabets and propositional atom carriers (strictly generalizing the
  countable polarized alphabet assumption while specializing directly to `EwaldAlphabet` and
  `NatAlphabet`).
- **Namespace**: All paper declarations across the six leaf modules live inside
  `namespace Papers.arxiv_2110_00798` (re-exported by `Papers.arxiv_2110_00798`).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`../arxiv_2110_00798.lean`](Papers/arxiv_2110_00798/) | Public re-export umbrella (`Papers.arxiv_2110_00798`) for all six leaf modules. |
| [`Defs.lean`](Papers/arxiv_2110_00798/Defs.lean) | Involutive converse (`Converse`), polarized countable alphabets (`IsPolarizedAlphabet`), sum realization `I ⊕ I`, concrete `EwaldAlphabet`/`NatAlphabet`, `GrammarFormula`, iterated prefixes `diaSeq`/`boxSeq`, list/finset folds, substitution `bind`, `IntFormula` lifting `liftInt`, and `GrammarAxiom`. |
| [`Semantics.lean`](Papers/arxiv_2110_00798/Semantics.lean) | Path chains (`SetRel.RelChain`), bi-relational frame conditions `(F1)`–`(F3)` (`IsBiRelational`), persistent forcing (`GrammarFormula.Forces`), monotonicity (`Forces.mono`), truth upper sets (`forcingUpperSet`), extension frame conditions (`GrammarAxiom.FrameCond`), validity/entailment (`ValidInExt`, `EntailsInExt`), `ULift` lowering, and concrete models (`unitRel`, `ewaldProdRel`). |
| [`Calculus.lean`](Papers/arxiv_2110_00798/Calculus.lean) | Hilbert calculus $\mathsf{HIK_m}(\Sigma, \mathcal{A})$ (`GrammarFormula.Theorem`), `IntProvable` embedding (`IntProvable.toGrammarTheorem`), uniform substitution (`Theorem.bind`), derived modal laws, syntactic derivability (`Derives`), local deduction theorem (`derives_insert_iff`), `ConsistentPair`, `SaturatedPair`, and Lindenbaum's lemma (`exists_saturatedPair_superset`). |
| [`Soundness.lean`](Papers/arxiv_2110_00798/Soundness.lean) | Soundness (`Theorem.validInExt`, `Derives.entailsInExt`), global consistency across all extensions via `unitRel` (`Theorem.not_bot`, `consistentPair_empty`, `consistentPair_empty_bot`), saturated-pair existence, and base-logic separations. |
| [`CanonicalModel.lean`](Papers/arxiv_2110_00798/CanonicalModel.lean) | Canonical worlds (`CanonicalWorld`), inclusion partial order (`CanonicalWorld.instPartialOrder`), canonical relations (`canonicalRel`), canonical valuation (`canonicalVal`), Existence Lemma (`dia_mem_iff`), Necessity Lemma (`box_mem_iff`), and Containment Lemma (`CanonicalWorld.instNonempty`, `instIsBiRelationalCanonicalRel`, `CanonicalWorld.satisfiesAxioms`). |
| [`Completeness.lean`](Papers/arxiv_2110_00798/Completeness.lean) | Truth Lemma (`CanonicalWorld.forces_iff`), strong completeness (`Derives.of_entailsInExt`, `Theorem.of_validInExt`), unified soundness-and-completeness equivalences (including `Type 0` polarized and `ULift` variants), and six-world `Fin 3 × Bool` extension separations (`d4Forward_separations`). |

## Source Correspondence Table

All declaration names below lie inside `namespace Papers.arxiv_2110_00798`.

| Source item (`body-1.tex` / `body-2.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 2, Alphabet (`body-1.tex`, lines 10–15) | `Converse`, `IsPolarizedAlphabet`, `IsPolarizedAlphabet.fwdEquivBwd`, `IsPolarizedAlphabet.equivSum`, `EwaldAlphabet`, `NatAlphabet` | Partitioned countable alphabet $\Sigma = \Sigma^+ \sqcup \Sigma^-$ and converse involution. |
| Section 2, Language (`body-1.tex`, lines 17–21) | `GrammarFormula`, `GrammarFormula.neg`, `GrammarFormula.biimp`, `GrammarFormula.bind` | Intuitionistic multi-modal syntax $\mathcal{L}(\Sigma)$ over atoms $P$. |
| Section 2, Definition 1 (`body-1.tex`, lines 23–48) | `IsBiRelational`, `IsBiRelational.of_f2_f3`, `UpperSet` | Bi-relational $\Sigma$-models with `(F1)`–`(F3)` and monotonic valuations. |
| Section 2, Definition 2 (`body-1.tex`, lines 57–80) | `GrammarFormula.Forces`, `GrammarFormula.ValidInModel` | Recursive Tarskian/Kripke satisfaction clauses $M, w \Vdash^\Sigma A$. |
| Section 2, Lemma 1 (`body-1.tex`, lines 83–89) | `GrammarFormula.Forces.mono`, `GrammarFormula.forcingUpperSet` | Persistence of forcing along $\le$. |
| Section 2, Definition 3 (`Axiomatization`; `body-1.tex`, lines 95–126) | `GrammarFormula.Theorem`, `IntProvable.toGrammarTheorem`, `GrammarFormula.Theorem.bind` | Hilbert system $\mathsf{HIK_m}(\Sigma)$ (`A0`–`A9`, `nec`, `mp`) and substitution closure. |
| Section 2, Figure 1 & Schemas (`body-1.tex`, lines 129–162) | `GrammarAxiom`, `GrammarAxiom.T`, `GrammarAxiom.four`, `GrammarAxiom.B`, `GrammarAxiom.five`, `SetRel.RelChain`, `GrammarAxiom.FrameCond`, `GrammarAxiom.SatisfiesAxioms` | $\mathrm{D}_x$, $\mathrm{IPA}$ (including $n=0$), named schemas, and frame correspondences. |
| Section 2, Definition 4 (`Terminology for Extensions`; `body-1.tex`, lines 164–168) | `GrammarFormula.Derives`, `GrammarFormula.ValidInModel`, `GrammarFormula.ValidInExt`, `GrammarFormula.EntailsInExt` | Extension calculus $\mathsf{HIK_m}(\Sigma, \mathcal{A})$, derivability, global truth, validity, and entailment. |
| Section 2, Remark 1 (`body-1.tex`, line 170) | `GrammarFormula.Theorem.of_empty`, `GrammarFormula.derives_of_empty`, `GrammarFormula.validInExt_empty_iff`, `GrammarFormula.entailsInExt_empty_iff` | Equivalence between $\mathsf{HIK_m}(\Sigma)$ and $\mathsf{HIK_m}(\Sigma, \emptyset)$. |
| Section 3, Theorem 1 (Soundness; `body-2.tex`, lines 8–14) | `GrammarFormula.Theorem.validInExt`, `GrammarFormula.Derives.entailsInExt` | Soundness for arbitrary extensions $(\Sigma, \mathcal{A})$. |
| Section 3, Definition 5 (`body-2.tex`, lines 20–22) | `GrammarFormula.ConsistentPair`, `GrammarFormula.consistentPair_iff_forall_list` | $\mathrm{IK_m}(\Sigma, \mathcal{A})$-consistent pairs $(\mathscr{A}, \mathscr{B})$. |
| Section 3, Definition 6 (`body-2.tex`, lines 26–40) | `GrammarFormula.SaturatedPair`, `GrammarFormula.SaturatedPair.*` | $\mathrm{IK_m}(\Sigma, \mathcal{A})$-saturated pairs (properties 1–5). |
| Section 3, Lemma 2 (Lindenbaum; `body-2.tex`, lines 44–53) | `GrammarFormula.ConsistentPair.exists_saturatedPair_superset` | Zorn's-lemma saturation extension for arbitrary $\Sigma, P$. |
| Section 3, Definition 7 (Canonical Model; `body-2.tex`, lines 57–71) | `CanonicalWorld`, `CanonicalWorld.instPartialOrder`, `canonicalRel`, `canonicalVal` | Canonical model $M^C(\Sigma, \mathcal{A}) = (W^C, \le^C, \{R_x^C\}, V^C)$. |
| Section 3, Lemma 3 (Existence Lemma; `body-2.tex`, lines 75–77) | `CanonicalWorld.dia_mem_iff` | Existence Lemma for $\langle x \rangle A$. |
| Section 3, Lemma 4 (Necessity Lemma; `body-2.tex`, lines 89–91) | `CanonicalWorld.box_mem_iff` | Necessity Lemma for $[x] A$. |
| Section 3, Lemma 5 (Containment Lemma; `body-2.tex`, lines 103–118) | `CanonicalWorld.instNonempty`, `instIsBiRelationalCanonicalRel`, `CanonicalWorld.satisfiesAxioms` | Non-emptiness, `(F1)`–`(F3)`, and $\mathrm{D}_x$/$\mathrm{IPA}$ frame conditions on $M^C$. |
| Section 3, Lemma 6 (Truth Lemma; `body-2.tex`, lines 122–142) | `CanonicalWorld.forces_iff` | Truth Lemma $M^C, w \Vdash^\Sigma A \iff A \in w.\mathrm{left}$. |
| Section 3, Theorem 2 (Completeness; `body-2.tex`, lines 145–151) | `GrammarFormula.Derives.of_entailsInExt`, `GrammarFormula.Theorem.of_validInExt`, `GrammarFormula.derives_iff_entailsInExt`, `GrammarFormula.theorem_iff_validInExt` | Strong and theorem completeness plus unified equivalences. |

## Formalization Notes

- **Compiled LaTeX definition numbering**: Under `llncs.cls`, `Axiomatization` and `Terminology for Extensions` in Section 2 are compiled as Definitions 3 and 4, so the three Section 3 definitions (`Consistent`, `Saturated`, and `Canonical Model`) compile as Definitions 5, 6, and 7.
- **Universe and language generality**: `ConsistentPair.exists_saturatedPair_superset` and `Derives.of_entailsInExt` are proved via Zorn's lemma (`zorn_le_nonempty₀`) for arbitrary converse alphabets `α : Type u` and atom types `P : Type v`, without requiring countability or polarization; `validInExt_of_ulift` and `entailsInExt_of_ulift` lift completeness across arbitrary universe levels, while `derives_iff_entailsInExt_ewald` and `derives_iff_entailsInExt_nat` recover the concrete countable polarized cases.
- **Seriality witness in Lemma 5**: In `CanonicalWorld.satisfiesAxioms`, the $\mathrm{D}_x$ case instantiates seriality at `GrammarFormula.top` ($\bot \supset \bot$) rather than a propositional atom tautology $p \supset p$, avoiding any implicit non-emptiness hypothesis on `P`.
- **Axioms**: Every theorem in this formalization relies exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2110_00798
```
