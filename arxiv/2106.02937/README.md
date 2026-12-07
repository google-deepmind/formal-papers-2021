# Generalized Linear One-Way Jumping Finite Automata (`arXiv:2106.02937`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of *Generalized Linear One-Way Jumping Finite Automata* by Ujjwal Kumar Mishra, Kalpana Mahalingam, and Rama Raghavan (`arXiv:2106.02937`).

## Source & Attribution

- **Title**: *Generalized Linear One-Way Jumping Finite Automata*
- **Author(s)**: Ujjwal Kumar Mishra, Kalpana Mahalingam, Rama Raghavan
- **Copyright**: Copyright © 2021 Ujjwal Kumar Mishra, Kalpana Mahalingam, Rama Raghavan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.02937 (`arXiv:2106.02937v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on canonical upstream formal-language carriers:

- `Mathlib.Computability.Language` (`Language`, `Language.reverse`, `Language.map`, `KStar.kstar`, concatenation `*`, intersection `⊓`)
- `Mathlib.Computability.DFA` (`DFA`, `Language.IsRegular`)
- `Mathlib.Computability.ContextFreeGrammar` (`ContextFreeGrammar`, `ContextFreeRule`, `Symbol`, `Language.IsContextFree`, `Language.isContextFree_reverse`)
- `Cslib.Computability.Languages.RegularLanguage` (`Cslib.Language.IsRegular.char`, `.mul`, `.kstar`)
- `CslibFrontier.Foundations.Computability.ContextFreeGrammar` (context-free grammar derivation helpers)

All paper-specific definitions, automata, intermediate lemmas, and theorems live strictly in `namespace Papers.arxiv_2106_02937` and are exported through `Papers/arxiv_2106_02937.lean`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2106_02937.lean` | Umbrella module re-exporting all 13 submodules |
| `Papers/arxiv_2106_02937/Defs.lean` | `Alpha2`, `Alpha3`, `ROWJFA`, `LOWJFA`, `GRLOWJFA`, `GLLOWJFA`, language classes `IsROWJ`/`IsLOWJ`/`IsGRLOWJ`/`IsGLLOWJ`, determinism, reindexing/alphabet-map invariance, and benchmark languages (`dyckLang`, `dyckC`, `anbnLang`, `nonrowjLang`, `equalABC`) |
| `Papers/arxiv_2106_02937/Reversal.lean` | Reversal duality between `GRLOWJFA`/`GLLOWJFA` and `ROWJFA`/`LOWJFA` (Section 5 Lemmas `xpyux`, `xpy`, Proposition, and Corollary) |
| `Papers/arxiv_2106_02937/Examples.lean` | Worked automata and language characterizations from Sections 2, 3, and 4 (`rowjfaExample1`, `exrlGRL`/`exrlGLL`, `exInterGRL`/`exInterGLL`, `nonrowjGRL`, `equalABCROWJ`) |
| `Papers/arxiv_2106_02937/DyckExamples.lean` | Dyck-family automata (`dyckGRL`, `dyckGLL`, `dyckGRL3`, `cDyckGRL`, `dcGLL`) and membership proofs (`D ∈ GRLOWJ ∩ GLLOWJ`, `Dc ∈ GLLOWJ`, `cD ∈ GRLOWJ`) |
| `Papers/arxiv_2106_02937/NonMembership.lean` | Shared `GRLOWJFA` head-step pumping and replay lemmas, plus Section 7 Lemma `a^nb^n` (`not_isGRLOWJ_anbnLang`) |
| `Papers/arxiv_2106_02937/OwjComparison.lean` | Proper inclusions `ROWJ ⊂ GRLOWJ` (Lemma `rowgrlow`) and `LOWJ ⊂ GLLOWJ` (Section 4 Lemmas, including `not_isLOWJ_dyckLang`) |
| `Papers/arxiv_2106_02937/DyckCNonMembership.lean` | Section 5 Lemma `dyckcon` (`not_isGRLOWJ_dyckC`) and incomparability of `GRLOWJ` and `GLLOWJ` (`grlowj_gllowj_incomparable`) |
| `Papers/arxiv_2106_02937/ContextFree.lean` | Section 6 regular and context-free comparisons: `REG ⊂ ROWJ/LOWJ/GRLOWJ/GLLOWJ`, full context-free pumping lemma (`contextFree_pumping_lemma`), `not_isContextFree_equalABC`, `isContextFree_dyckLang`, `isContextFree_dyckC`, and `CF` incomparability with `ROWJ`, `LOWJ`, `GRLOWJ`, `GLLOWJ` |
| `Papers/arxiv_2106_02937/LBA.lean` | Nondeterministic linear bounded automata (`LinearBoundedAutomaton`, `IsLBAAccepted`) and closure under reversal (`IsLBAAccepted.reverse`) |
| `Papers/arxiv_2106_02937/LBASimulation.lean` | Sliding-window LBA simulation proving `IsGRLOWJ.isLBAAccepted` and `IsGLLOWJ.isLBAAccepted` |
| `Papers/arxiv_2106_02937/ContextSensitiveDefs.lean` | Context-sensitive (noncontracting) grammars (`ContextSensitiveGrammar`, `IsContextSensitive`), Kuroda 2-track production system, and soundness (`kuroda_sound`, `isContextSensitive_of_kuroda`) |
| `Papers/arxiv_2106_02937/ContextSensitive.lean` | Kuroda completeness (`IsLBAAccepted.isContextSensitive`) and Proposition `csgrl` (`grlowj_ssubset_cs`, `gllowj_ssubset_cs`, `grlowj_ssubset_lba`, `gllowj_ssubset_lba`) |
| `Papers/arxiv_2106_02937/Closure.lean` | Section 7 Proposition on non-closure of `GRLOWJ` and `GLLOWJ` under intersection, concatenation, and reversal |

## Paper Coverage

Every compiled definition, example, note, lemma, proposition, and corollary in `main.tex` is formalized in `namespace Papers.arxiv_2106_02937`:

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2: `ROWJFA`, `LOWJFA` (`main.tex:66-69`) | `ROWJFA`, `ROWJFA.Step`, `ROWJFA.language`, `IsROWJ`, `LOWJFA`, `LOWJFA.Step`, `LOWJFA.language`, `IsLOWJ` | `Defs.lean` |
| Section 2, Example 1 (`main.tex:74-98`) | `rowjfaExample1`, `rowjfaExample1_language`, `rowjfaExample1_abbaa` | `Examples.lean` |
| Section 3, Definition `grld` (`main.tex:107-120`) | `GRLOWJFA`, `GRLOWJFA.Step`, `GRLOWJFA.language`, `IsGRLOWJ`, `NoRightOverlap` | `Defs.lean` |
| Section 3, Definition `glld` (`main.tex:123-135`) | `GLLOWJFA`, `GLLOWJFA.Step`, `GLLOWJFA.language`, `IsGLLOWJ`, `NoLeftOverlap` | `Defs.lean` |
| Section 3, Example `exrl` (`main.tex:140-164`) | `exrlGRL`, `exrlGLL`, `exrlGRLLang`, `exrlGLLLang`, `exrlGRL_language`, `exrlGLL_language` | `Examples.lean` |
| Section 3, Example (`main.tex:170-188`) & Note (`main.tex:190-192`) | `exInterGRL`, `exInterGLL`, `exInterLang`, `exInterGRL_language`, `exInterGLL_language`, `grlowj_inter_gllowj_nonempty` | `Examples.lean` |
| Section 4: `ROWJ ⊆ GRLOWJ`, `LOWJ ⊆ GLLOWJ` (`main.tex:199`) | `ROWJFA.toGRLOWJFA`, `ROWJFA.language_toGRLOWJFA`, `IsROWJ.isGRLOWJ`, `IsLOWJ.isGLLOWJ` | `OwjComparison.lean` |
| Section 4, Example `nonrowj` (`main.tex:200-203`) | `nonrowjLang`, `nonrowjGRL`, `nonrowjGRL_language`, `isGRLOWJ_nonrowjLang` | `Defs.lean`, `Examples.lean` |
| Section 4, Lemma `rowgrlow` (`main.tex:206-208`) | `not_isROWJ_nonrowjLang`, `exists_isGRLOWJ_not_isROWJ`, `rowj_ssubset_grlowj` | `OwjComparison.lean` |
| Section 4, Example `dyckgll` (`main.tex:213-215`) | `dyckLang`, `dyckGLL`, `dyckGLL_language`, `isGLLOWJ_dyckLang` | `Defs.lean`, `DyckExamples.lean` |
| Section 4, Lemma (`main.tex:218-232`) | `not_isLOWJ_dyckLang` | `OwjComparison.lean` |
| Section 4, Lemma (`main.tex:236-238`) | `exists_isGLLOWJ_not_isLOWJ`, `lowj_ssubset_gllowj` | `OwjComparison.lean` |
| Section 5, Lemma `xpyux` (`main.tex:254-259`) | `grl_step_jump_iff_gll_reverse` | `Reversal.lean` |
| Section 5, Lemma `xpy` (`main.tex:261-266`) | `grl_step_wrap_iff_gll_reverse` | `Reversal.lean` |
| Section 5, Proposition (`main.tex:248-271`) | `GRLOWJFA.language_reverse`, `GLLOWJFA.language_reverse`, `isGRLOWJ_iff_reverse_isGLLOWJ`, `isGLLOWJ_iff_reverse_isGRLOWJ` | `Reversal.lean` |
| Section 5, Corollary (`main.tex:273-275`) | `reverse_mem_grlowj_inter_gllowj` | `Reversal.lean` |
| Section 5, Example `Dc` (`main.tex:280-282`) | `dyckC`, `dcGLL`, `dcGLL_language`, `isGLLOWJ_dyckC` | `Defs.lean`, `DyckExamples.lean` |
| Section 5, Lemma `dyckcon` (`main.tex:286-319`) | `not_isGRLOWJ_dyckC` | `DyckCNonMembership.lean` |
| Section 5, Proposition (`main.tex:323-325`) | `exists_isGRLOWJ_not_isGLLOWJ`, `exists_isGLLOWJ_not_isGRLOWJ`, `grlowj_gllowj_incomparable` | `DyckCNonMembership.lean` |
| Section 6, Lemma `regrowj` (`main.tex:332-334`) | `isROWJ_of_isRegular`, `isLOWJ_of_isRegular`, `not_isRegular_rowjfaExample1`, `reg_ssubset_rowj`, `reg_ssubset_lowj` | `ContextFree.lean` |
| Section 6, Lemma `cfrowj` (`main.tex:337-339`) | `equalABCROWJ`, `isROWJ_equalABC`, `not_isContextFree_equalABC`, `isContextFree_dyckLang`, `cf_rowj_incomparable`, `cf_lowj_incomparable` | `Examples.lean`, `ContextFree.lean` |
| Section 6, Proposition `reggrl` (`main.tex:341-343`) | `isGRLOWJ_of_isRegular`, `isGLLOWJ_of_isRegular`, `reg_ssubset_grlowj`, `reg_ssubset_gllowj` | `ContextFree.lean` |
| Section 6, Proposition `cfgrl` (`main.tex:345-351`) | `isContextFree_dyckC`, `cf_grlowj_incomparable`, `cf_gllowj_incomparable` | `ContextFree.lean` |
| Section 6, Proposition `csgrl` (`main.tex:353-384`) | `IsGRLOWJ.isLBAAccepted`, `IsGLLOWJ.isLBAAccepted`, `IsLBAAccepted.isContextSensitive`, `IsGRLOWJ.isContextSensitive`, `IsGLLOWJ.isContextSensitive`, `grlowj_ssubset_cs`, `gllowj_ssubset_cs`, `grlowj_ssubset_lba`, `gllowj_ssubset_lba` | `LBASimulation.lean`, `ContextSensitive.lean` |
| Section 6, Figure `chlang` (`main.tex:386-447`) | Inclusion chain `REG ⊂ ROWJ ⊂ GRLOWJ ⊂ CS`, `REG ⊂ LOWJ ⊂ GLLOWJ ⊂ CS`, and incomparability results `grlowj_gllowj_incomparable`, `cf_{rowj,lowj,grlowj,gllowj}_incomparable` | `OwjComparison.lean`, `DyckCNonMembership.lean`, `ContextFree.lean`, `ContextSensitive.lean` |
| Section 7, Note `dyckgrl` (`main.tex:453-455`) | `dyckGRL`, `dyckGRL_language`, `isGRLOWJ_dyckLang`, `isGRLOWJ_dyckLang3` | `DyckExamples.lean` |
| Section 7, Lemma `a^nb^n` (`main.tex:459-476`) | `anbnLang`, `not_isGRLOWJ_anbnLang` | `Defs.lean`, `NonMembership.lean` |
| Section 7, Proposition (`main.tex:478-493`) & `GLLOWJ` counterparts (`main.tex:451`) | `cDyckGRL`, `cDyckGRL_language`, `isGRLOWJ_cDyck`, `grlowj_not_closed_inter`, `grlowj_not_closed_mul`, `grlowj_not_closed_reverse`, `grlowj_closure_properties`, `gllowj_not_closed_inter`, `gllowj_not_closed_mul`, `gllowj_not_closed_reverse`, `gllowj_closure_properties` | `DyckExamples.lean`, `Closure.lean` |

## Verification

Build, module-system, axiom, and linter checks (all passing with zero warnings and zero `sorry`):

```bash
lake build
lake exe module-system Papers.arxiv_2106_02937
lake exe axioms --module Papers.arxiv_2106_02937
lake exe runLinter --no-build
```
