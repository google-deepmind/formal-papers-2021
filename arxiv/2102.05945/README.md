# A Formal Proof of Modal Completeness for Provability Logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Maggesi and Cosimo Perini Brogi, *A formal proof of modal completeness for provability logic* (`arXiv:2102.05945`, DOI `10.4230/LIPIcs.ITP.2021.26`).

## Formalization Notes

All mathematical definitions, lemmas, and theorems in `glpaper.tex` (`arXiv:2102.05945`) are formalized faithfully in `Papers.arxiv_2102_05945`. Noticeable minor formalization notes (not mathematical discrepancies in the source):

- In `TRANSNT_IMP_LOB` (Section 1.2), the source includes the domain-support hypothesis `∀ x y, R x y → x ∈ W ∧ y ∈ W`, which is not needed for the implication; `Papers.arxiv_2102_05945.transNT_imp_lob` states the generalized theorem without it (while `Papers.arxiv_2102_05945.transNT_eq_lob` keeps the support assumption matching `TRANSNT_EQ_LOB`).
- In `ACCESSIBILITY_LEMMA` (Section 3.2) and `GL_truth_lemma` (Section 3.3), the source includes unused ambient assumptions (`¬ GLProves p` and an auxiliary `M` containing `¬ p`); `Papers.arxiv_2102_05945.accessibility_lemma` and `Papers.arxiv_2102_05945.gl_truth_lemma` state the clean sharp versions directly.
- Section 3.3 describes the HOL Light ML proof-search tactics `GL_TAC` and `GL_RULE`; `Papers.arxiv_2102_05945.gl_box_iff_th` is proved directly as a theorem of `GLProves`.

## Source & Attribution

- **Title**: A formal proof of modal completeness for provability logic
- **Authors**: Marco Maggesi, Cosimo Perini Brogi
- **Copyright**: Copyright © 2021 Marco Maggesi and Cosimo Perini Brogi (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2102.05945](https://arxiv.org/abs/2102.05945) (`arXiv:2102.05945v1`, DOI `10.4230/LIPIcs.ITP.2021.26`, published in ITP 2021)
- **Source Paper License**: CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); full legal text at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted work are provided as-is and without warranties of any kind, to the extent permitted under Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2102_05945.lean` and `Papers/arxiv_2102_05945/*.lean`), and `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes all mathematical definitions, frame correspondences, axiomatic derivations, soundness, standard countermodel construction, truth lemma, completeness, and bisimulation transfer from the Introduction and Sections 1–3 of `glpaper.tex`. Note that `GL_TAC` and `GL_RULE` in Section 3.3 are HOL Light ML proof-search tactics rather than mathematical theorems; their mathematical underlying engine is `Papers.arxiv_2102_05945.completeness_theorem`, and concrete derived object-level lemmas such as `Papers.arxiv_2102_05945.gl_box_iff_th` are proved directly in `HilbertCalculus.lean`.

## Module Structure

| Module | Source section | Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2102_05945`](Papers/arxiv_2102_05945/) | Full paper | Public re-export umbrella for the formalization |
| [`SyntaxSemantics`](Papers/arxiv_2102_05945/SyntaxSemantics.lean) | Section 1 (`synsem`) | Modal syntax `Form`, embedding into `ModalFormula String`, Kripke forcing `holds` / `holdsIn` / `Valid`, `IsTransNT`, `IsITF`, and Löb frame correspondence (`lob_imp_transNT`, `transNT_imp_lob`, `transNT_eq_lob`, `itf_nt`) |
| [`HilbertCalculus`](Papers/arxiv_2102_05945/HilbertCalculus.lean) | Section 2 (`axiom`) | Inductive axioms `GLAxiom` and provability `GLProves`, classical and modal internal lemmas (`gl_modusponens_th`, `gl_and_elim`, `gl_box_iff_th`, `gl_box_trans`), soundness (`gl_transNT_valid`, `gl_itf_valid`), and consistency (`gl_consistent`) |
| [`MaximalConsistent`](Papers/arxiv_2102_05945/MaximalConsistent.lean) | Section 3.1 (`compl`) | Finite list conjunctions (`conjList`, `conjList_map_box`), subformula closure (`Subformula`), consistency (`IsConsistent`), and maximal consistent lists (`IsMaximalConsistent`, `maximalConsistent_lemma`, `maximalConsistent_mem_not`, `maximalConsistent_mem_cases`) |
| [`StandardModel`](Papers/arxiv_2102_05945/StandardModel.lean) | Sections 3.1–3.2 (`sec:max`) | Standard frames and models (`IsStandardFrame`, `IsStandardModel`), Lindenbaum maximal extension (`extend_maximalConsistent`, `nonempty_maximalConsistent`), canonical accessibility (`standardRel`), `ITF` verification (`itf_maximalConsistent`), and the box-witness accessibility lemma (`accessibility_lemma`) |
| [`Completeness`](Papers/arxiv_2102_05945/Completeness.lean) | Intro & Sections 3.3–3.4 (`sec:bisim`) | Truth lemma (`gl_truth_lemma`), completeness on `List Form` (`completeness_theorem`), Kripke bisimulations (`IsBisimulation`, `Bisimilar`) via `SetRel.IsBisimulationBetween`, invariance (`bisimilar_holds`, `bisimilar_holdsIn`, `bisimilar_valid`), generalized completeness on any infinite type (`completeness_theorem_gen`), and full characterizations (`gl_iff_valid_itf`, `gl_iff_valid_transNT`) |
