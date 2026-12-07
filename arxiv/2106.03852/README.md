# Generalized Circular One-Way Jumping Finite Automata (`arXiv:2106.03852`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Generalized Circular One-Way Jumping Finite Automata* by Ujjwal Kumar Mishra, Kalpana Mahalingam, and Rama Raghavan (`arXiv:2106.03852`). Every definition, example, note, lemma, proposition, and corollary in the compiled source (`main.tex`) is formalized under `namespace Papers.arxiv_2106_03852` and proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Generalized Circular One-Way Jumping Finite Automata*
- **Author(s)**: Ujjwal Kumar Mishra, Kalpana Mahalingam, Rama Raghavan
- **Copyright**: Copyright © 2021 Ujjwal Kumar Mishra, Kalpana Mahalingam, Rama Raghavan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03852 (`arXiv:2106.03852v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Design Highlights

- **Canonical Mathlib foundations:** Languages use `Mathlib`'s `Language α`, regular languages (`REG`) use `Language.IsRegular` (`DFA`), context-free languages (`CF`) use `Language.IsContextFree` (`ContextFreeGrammar`), and the Dyck language `dyckLang` is defined directly as the image of `Mathlib`'s `DyckWord.toList`.
- **Self-contained formal-language proofs:** Rather than axiomatizing textbook prerequisites cited in the paper, this formalization proves the context-free pumping lemma (`contextFree_pumping_lemma`), the strict inclusions and incomparability results for `ROWJ`/`LOWJ` (Lemmas 6–7, Note 4), Kuroda's theorem that every linear bounded automaton language is context-sensitive (`LinearBoundedAutomaton.isContextSensitive_accepts`), and an explicit linear bounded automaton simulator for arbitrary `GRCOWJFA`s (`grcowjfaToLBA`) unconditionally under standard Lean axioms.
- **Universe-polymorphic alphabet statements:** All class comparison, Chomsky hierarchy, and non-closure theorems are stated over arbitrary finite alphabets `{α : Type u} [Fintype α]` meeting the exact cardinality lower bound (`2 ≤ Fintype.card α` or `3 ≤ Fintype.card α`), matching the paper's convention that an alphabet is a finite set `Σ`.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2106_03852.lean` | Public umbrella re-exporting all 16 submodules. |
| `Papers/arxiv_2106_03852/Defs.lean` | Core models (`ROWJFA`, `LOWJFA`, `GRLOWJFA`, `GLLOWJFA`, `GRCOWJFA`, `GLCOWJFA`), `RightNearest`/`LeftNearest`, language classes, Lemma 1 (``), `BinSym`, `TriSym`, `dyckLang`. |
| `Papers/arxiv_2106_03852/ContextFreePumping.lean` | Self-contained context-free pumping lemma (`contextFree_pumping_lemma`), non-context-freeness of equal-count ternary languages, and `dyckLang_isContextFree`. |
| `Papers/arxiv_2106_03852/ReversalDuality.lean` | Reversal dualities for `ROWJ`/`LOWJ`, `GRLOWJ`/`GLLOWJ` (Lemma 3), `GRCOWJ`/`GLCOWJ` (Lemma 4, Proposition 2, Corollary 1), and `ROWJ ⊆ GRCOWJ ∩ GRLOWJ`. |
| `Papers/arxiv_2106_03852/AlphabetTransfer.lean` | Injective alphabet-embedding transfer lemmas for all jumping language classes. |
| `Papers/arxiv_2106_03852/LinearComparisons.lean` | Example 5 (``), Note 4 (``), and Example 6 (`dyckLang ∈ GRLOWJ`). |
| `Papers/arxiv_2106_03852/Examples.lean` | Examples 1, 2 (``), 3, 4 (`c^* a b c^*`), and Note 3 (`GRCOWJ ∩ GLCOWJ ∩ GRLOWJ ∩ GLLOWJ ≠ ∅`). |
| `Papers/arxiv_2106_03852/JumpingComparison.lean` | `JFA` and `GJFA` models and formalizations of Note 1 and Note 2 (including pairwise distinctness of all five models on Example 2). |
| `Papers/arxiv_2106_03852/NonGRCOWJ.lean` | Front-`a` chain pumping engine, Lemma 2 (`dyckLang ∉ GRCOWJ`), Lemma 8 (`a^n b^n ∉ GRCOWJ`), Proposition 1 (`GRLOWJ ⊄ GRCOWJ`), Example 7 (`L_c`), Lemma 5 (`L_c ∉ GRCOWJ`), Proposition 3 (`GRCOWJ` and `GLCOWJ` incomparable). |
| `Papers/arxiv_2106_03852/ContextSensitive.lean` | Monotonic context-sensitive grammars (`ContextSensitiveGrammar`, `CS`), reversal and embedding closure, `dyckLang_isContextSensitive`, and `LinearBoundedAutomaton`. |
| `Papers/arxiv_2106_03852/KurodaGrammar.lean` | Kuroda context-sensitive grammar encoding of an arbitrary LBA and completeness proof. |
| `Papers/arxiv_2106_03852/Kuroda.lean` | Soundness proof and Kuroda's theorem (`LinearBoundedAutomaton.isContextSensitive_accepts`). |
| `Papers/arxiv_2106_03852/LBASimulationCore.lean` | LBA simulator `grcowjfaToLBA` (sliding tail window + priority bubble sort + unmark) and single-step simulation. |
| `Papers/arxiv_2106_03852/LBASimulation.lean` | Simulation invariant, `isGRCOWJ_isContextSensitive`, `isGLCOWJ_isContextSensitive`, `GRCOWJ_subset_CS`, `GLCOWJ_subset_CS`. |
| `Papers/arxiv_2106_03852/ChomskyHierarchy.lean` | Lemmas 6–7 (`REG ⊂ ROWJ`, `CF` and `ROWJ` incomparable) and Propositions 4–6 (`REG ⊂ GRCOWJ`, `CF` and `GRCOWJ` incomparable, `GRCOWJ ⊂ CS`, plus `GLCOWJ` counterparts). |
| `Papers/arxiv_2106_03852/KleeneStarNonClosure.lean` | Example 8 (`L_{ab}`) and Proposition 7 (`GRCOWJ` and `GLCOWJ` not closed under Kleene star). |
| `Papers/arxiv_2106_03852/ClosureProperties.lean` | Proposition 8 (`GRCOWJ` and `GLCOWJ` not closed under intersection, concatenation, reversal, or Kleene star). |

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2106_03852`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §2 `ROWJFA` / `LOWJFA` (l.58–61) | `ROWJFA`, `ROWJFA.Step`, `ROWJFA.accepts`, `ROWJ`, `LOWJFA`, `LOWJFA.Step`, `LOWJFA.accepts`, `LOWJ` |
| Example 1 (l.64–86) | `example1ROWJFA`, `example1Lang`, `example1ROWJFA_accepts` |
| Note 1 (l.88–90) | `JFA`, `example1JFA`, `example1JFALang`, `example1JFA_accepts` |
| Definition 1 `` (l.97–110) | `RightNearest`, `GRLOWJFA`, `GRLOWJFA.Step`, `GRLOWJFA.accepts`, `GRLOWJ` |
| Definition 2 `` (l.113–125) | `LeftNearest`, `GLLOWJFA`, `GLLOWJFA.Step`, `GLLOWJFA.accepts`, `GLLOWJ` |
| Example 2 `` (l.130–151) | `example2GRLOWJFA`, `example2GRLLang`, `example2GRLOWJFA_accepts`, `example2GLLOWJFA`, `example2GLLLang`, `example2GLLOWJFA_accepts` |
| Definition 3 `` (l.161–167) | `GRCOWJFA`, `GRCOWJFA.Step`, `GRCOWJFA.accepts`, `GRCOWJ` |
| Definition 4 `` (l.170–175) | `GLCOWJFA`, `GLCOWJFA.Step`, `GLCOWJFA.accepts`, `GLCOWJ` |
| Example 3 (l.179–204) | `example3GRCOWJFA`, `example3GRCLang`, `example3GRCOWJFA_accepts`, `example3GLCOWJFA`, `example3GLCLang`, `example3GLCOWJFA_accepts` |
| Note 2 (l.206–208) | `GJFA`, `example2GJFA`, `example2GJFALang`, `example2GJFA_accepts`, `example2_five_models_pairwise_distinct` |
| Example 4 (l.210–222) | `commonGRCOWJFA`, `commonGLCOWJFA`, `commonGRLOWJFA`, `commonGLLOWJFA`, `cStarABCStar`, `commonGRCOWJFA_accepts`, `commonGLCOWJFA_accepts`, `commonGRLOWJFA_accepts`, `commonGLLOWJFA_accepts` |
| Note 3 (l.225–227) | `cStarABCStar_mem_all_four`, `GRCOWJ_inter_GLCOWJ_inter_GRLOWJ_inter_GLLOWJ_nonempty` |
| Lemma 1 `` (l.230–233) | `GRCOWJFA.step_prepend_append`, `GRCOWJFA.step_prepend`, `GLCOWJFA.step_append_append`, `GLCOWJFA.step_append` |
| §4 basic inclusions (l.239) | `ROWJ_subset_GRCOWJ_inter_GRLOWJ`, `LOWJ_subset_GLCOWJ_inter_GLLOWJ` |
| Example 5 `` (l.242–247) | `nonRowjLang`, `nonRowjGRCOWJFA`, `nonRowjGRCOWJFA_accepts`, `nonRowjGRLOWJFA`, `nonRowjGRLOWJFA_accepts`, `nonRowjLang_not_isROWJ` |
| Note 4 `` (l.250–253) | `ROWJ_ssubset_GRCOWJ_inter_GRLOWJ`, `LOWJ_ssubset_GLCOWJ_inter_GLLOWJ` |
| Example 6 `` (l.257–260) | `dyckLang`, `dyckGRLOWJFA`, `dyckGRLOWJFA_accepts`, `dyckLang_isGRLOWJ` |
| Lemma 2 `` (l.263–276) | `dyckLang_not_isGRCOWJ` |
| Proposition 1 (l.278–280) | `GRLOWJ_not_subset_GRCOWJ`, `GLLOWJ_not_subset_GLCOWJ` |
| Lemma 3 (l.288–290) | `isGRLOWJ_reverse_iff`, `isGLLOWJ_reverse_iff` |
| Proposition 2 (l.295–310) | `isGRCOWJ_reverse_iff`, `isGLCOWJ_reverse_iff`, `exists_GLCOWJ_eq_reverse`, `exists_GRCOWJ_eq_reverse` |
| Lemma 4 `` (l.301–306) | `GRCOWJFA.step_factored_iff_reverse_step`, `GRCOWJFA.step_iff_reverse_step` |
| Corollary 1 (l.312–314) | `mem_GRCOWJ_inter_GLCOWJ_reverse` |
| Example 7 `` (l.318–328) | `lcGLCOWJFA`, `lcLang`, `lcLang_isGLCOWJ`, `lcLang_ends_with_c`, `anbnanbnc_mem_lcLang`, `lcLang_count_a_eq_b` |
| Lemma 5 `` (l.332–350) | `lcLang_not_isGRCOWJ` |
| Proposition 3 (l.354–356) | `GRCOWJ_GLCOWJ_incomparable` |
| Lemma 6 `` (l.363–365) | `REG_ssubset_ROWJ`, `REG_ssubset_LOWJ` |
| Lemma 7 `` (l.368–370) | `CF_ROWJ_incomparable`, `CF_LOWJ_incomparable` |
| Proposition 4 `` (l.372–374) | `REG_ssubset_GRCOWJ`, `REG_ssubset_GLCOWJ` |
| Proposition 5 `` (l.376–381) | `CF_GRCOWJ_incomparable`, `CF_GLCOWJ_incomparable` |
| Proposition 6 `` (l.383–402) | `LinearBoundedAutomaton.isContextSensitive_accepts`, `GRCOWJ_subset_CS`, `GLCOWJ_subset_CS`, `GRCOWJ_ssubset_CS`, `GLCOWJ_ssubset_CS` |
| Example 8 `` (l.409–411) | `abGRCOWJFA`, `labLang`, `labLang_isGRCOWJ`, `anbn_mem_labLang`, `labLang_count_a_eq_b` |
| Proposition 7 (l.413–432) | `cLabGRCOWJFA`, `cLabLang`, `cLabGRCOWJFA_accepts`, `cLabLang_isGRCOWJ`, `cLabStar_not_isGRCOWJ`, `GRCOWJ_not_closed_kstar`, `GLCOWJ_not_closed_kstar` |
| Lemma 8 `` (l.435–437) | `anbnLang`, `anbnLang_not_isGRCOWJ` |
| Proposition 8 (l.440–455) | `GRCOWJ_not_closed_inter`, `GRCOWJ_not_closed_mul`, `GRCOWJ_not_closed_reverse`, `GRCOWJ_non_closure_properties`, `GLCOWJ_not_closed_inter`, `GLCOWJ_not_closed_mul`, `GLCOWJ_not_closed_reverse`, `GLCOWJ_non_closure_properties` |

## Verification

Verified on Lean 4 (`v4.36.0`) with zero `sorry`, zero warnings, and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
