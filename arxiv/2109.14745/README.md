# On the independence of Robinson's set of axioms for propositional calculus

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Benoît Jubin's note *"On the independence of Robinson's set of axioms for propositional calculus"* (`arXiv:2109.14745`, revision `v2`).

## Source & Attribution

- **Title**: *On the independence of Robinson's set of axioms for propositional calculus*
- **Author(s)**: Benoît Jubin
- **Copyright**: Copyright © 2021 Benoît Jubin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.14745v4 (`arXiv:2109.14745`, revision `v2`, submitted 2021-09-29, updated 2022-08-18); arXiv math.LO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, truth tables, and independence theorems in `main.tex` (`arXiv:2109.14745v4`, originally dated 29 September 2021, updated 18 August 2022 with the Addendum) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Specifically, over the abstract logical-matrix and Hilbert-calculus framework (`MatrixLogic.LogicalMatrix`, `MatrixLogic.SetFmlaCalculus`, `MatrixLogic.SetFmlaProvable`, `MatrixLogic.IsSetFmlaLogic`), we formalize:

1. **Normality of implication tables & propositional calculi** ([`Papers/arxiv_2109_14745/Calculus.lean`](Papers/arxiv_2109_14745/Calculus.lean)):
   - Characterization of normal implication tables (`IsNormalMatrix`) as precisely those logical matrices validating modus ponens (`isNormalMatrix_iff_mpRule_sound`, `isNormalMatrix_iff_forall_mp`), together with the general countermodel unprovability criterion (`not_setFmlaProvable_of_countermodel`).
   - First-order algebraic signature `robinsonLanguage` with primitive connectives $\{\bot, \neg, \to, \wedge, \vee\}$ (joining Robinson's negation and falsum axiom sets per Footnote 2), Robinson's 12 axiom schemas `(K)`, `(S)`, `peirce`, `andelimr`, `andeliml`, `andintro`, `orintror`, `orintrol`, `orelim` (plus the commuted `orelim` variant of Footnote 3), `contrap`, `notelim`, and `falseelim`, and modus ponens `mp` (`robinsonCalculus`, `robinsonCalculusComm`).
   - Purely implicational signature `implicationalLanguage` and the Meyer–Parks calculus `{B', W, pon, X, mp}` (`meyerParksCalculus`, `meyerParksWithoutBPrimeCalculus`).
   - Classical two-valued Boolean soundness sanity checks (`robinsonCalculus_soundFor_bool`, `meyerParksCalculus_soundFor_bool`).

2. **Independence of `(S)` and `(K)` in Robinson's calculus** ([`Papers/arxiv_2109_14745/RobinsonIndependence.lean`](Papers/arxiv_2109_14745/RobinsonIndependence.lean)):
   - **Normal five-valued table (`robinsonFiveMatrix`)**: truth tables on `Fin 5` with unique designated value `0`, normality (`robinsonFiveMatrix_isNormal`), validity of modus ponens and all 11 remaining Robinson axioms (and commuted `orelim`), non-designation of `(S)` under `[p ← 3, q ← 0, r ← 2]` (`robinsonS_five_counterexample_eval`), syntactic unprovability of `(S)` (`not_provable_robinsonS_without_S`, `not_provable_robinsonS_comm_without_S`), and existence of a normal five-valued Tarskian logic validating modus ponens and all Robinson axioms except `(S)` (`exists_normal_fiveValued_logic_without_S`).
   - **Normal four-valued table (`robinsonFourMatrix`)**: truth tables on `Fin 4` with designated values `{0, 1, 2}`, normality (`robinsonFourMatrix_isNormal`), validity of modus ponens and all 11 remaining Robinson axioms (and commuted `orelim`), non-designation of `(K)` under `[p ← 2, q ← 1]` (`robinsonK_four_counterexample_eval`), syntactic unprovability of `(K)` (`not_provable_robinsonK_without_K`, `not_provable_robinsonK_comm_without_K`), and existence of a normal four-valued Tarskian logic validating modus ponens and all Robinson axioms except `(K)` (`exists_normal_fourValued_logic_without_K`).

3. **Addendum: Independence of `B'` from `{W, pon, X}`** ([`Papers/arxiv_2109_14745/MeyerParksAddendum.lean`](Papers/arxiv_2109_14745/MeyerParksAddendum.lean)):
   - **Normal three-valued table (`meyerParksThreeMatrix`)**: implication table on `Fin 3` with designated values `{0, 1}`, normality (`meyerParksThreeMatrix_isNormal`), validity of modus ponens and `{W, pon, X}`, non-designation of `B'` under `[p ← 1, q ← 0, r ← 1]` (`meyerParksBPrime_three_counterexample_eval`), syntactic unprovability of `B'` (`not_provable_meyerParksBPrime_from_W_pon_X`, `not_provable_meyerParksBPrime_without_BPrime`), and existence of a normal three-valued Tarskian logic validating modus ponens and `{W, pon, X}` without validating `B'` (`exists_normal_threeValued_logic_without_BPrime`).

## Section-to-Module Mapping

| Source Location (`main.tex`) | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Footnote 1 (lines 21–23) | Normality of implication table $\iff$ modus ponens soundness | [`Papers/arxiv_2109_14745/Calculus.lean`](Papers/arxiv_2109_14745/Calculus.lean): `IsNormalMatrix`, `isNormalMatrix_iff_forall_mp`, `isNormalMatrix_iff_mpRule_sound` |
| Equations `(1)`–`(13)` & Footnotes 2–3 (lines 28–47) | Robinson's joined 12 axioms `(K)`–`falseelim` (Footnote 2), commuted `orelim` (Footnote 3), and `mp` | [`Papers/arxiv_2109_14745/Calculus.lean`](Papers/arxiv_2109_14745/Calculus.lean): `robinsonLanguage`, `robinsonK`–`robinsonFalseElim`, `robinsonOrElimComm`, `robinsonCalculus`, `robinsonCalculusComm` |
| Lines 49–110 & Eq. `(14)` | Normal 5-valued table (designated `0`), counterexample `[p ← 3, q ← 0, r ← 2]` for `(S)` | [`Papers/arxiv_2109_14745/RobinsonIndependence.lean`](Papers/arxiv_2109_14745/RobinsonIndependence.lean): `robinsonFiveMatrix`, `robinsonFiveMatrix_isNormal`, `robinsonS_five_counterexample_eval`, `not_provable_robinsonS_without_S`, `exists_normal_fiveValued_logic_without_S` |
| Lines 112–170 & Eq. `(15)` | Normal 4-valued table (designated `{0, 1, 2}`), counterexample `[p ← 2, q ← 1]` for `(K)` | [`Papers/arxiv_2109_14745/RobinsonIndependence.lean`](Papers/arxiv_2109_14745/RobinsonIndependence.lean): `robinsonFourMatrix`, `robinsonFourMatrix_isNormal`, `robinsonK_four_counterexample_eval`, `not_provable_robinsonK_without_K`, `exists_normal_fourValued_logic_without_K` |
| Addendum, Eqs. `(16)`–`(19)` (lines 172–181) | Meyer–Parks implicational axioms `B'`, `W`, `pon`, `X` | [`Papers/arxiv_2109_14745/Calculus.lean`](Papers/arxiv_2109_14745/Calculus.lean): `implicationalLanguage`, `meyerParksBPrime`, `meyerParksW`, `meyerParksPon`, `meyerParksX`, `meyerParksCalculus` |
| Addendum, lines 182–198 & Eq. `(20)` | Normal 3-valued table (designated `{0, 1}`), counterexample `[p ← 1, q ← 0, r ← 1]` for `B'` | [`Papers/arxiv_2109_14745/MeyerParksAddendum.lean`](Papers/arxiv_2109_14745/MeyerParksAddendum.lean): `meyerParksThreeMatrix`, `meyerParksThreeMatrix_isNormal`, `meyerParksBPrime_three_counterexample_eval`, `not_provable_meyerParksBPrime_without_BPrime`, `exists_normal_threeValued_logic_without_BPrime` |
