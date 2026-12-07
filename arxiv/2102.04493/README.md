# Determining When an Algebra Is an Evolution Algebra (`arXiv:2102.04493v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source file: `arXiv_Final_Revised_Version-MB-PM-VV-886888.tex` (`arXiv:2102.04493v1`).

### 1. Sign typo in displayed diagonalization of $P^{-1} M_1^{-1} M_2 P$ (Example ``, line 1363)

- **Location**: `arXiv_Final_Revised_Version-MB-PM-VV-886888.tex:1358-1365` (specifically line 1363), Example `` (*Evolution algebra for deformed auto-tetraploid inheritance*).
- **Printed claim**: For $\varepsilon > 0$ and $S_\varepsilon = \sqrt{3\varepsilon(3\varepsilon + 4)}$, with $P$ given at lines 1369–1377, the paper displays
  $$P^{-1} M_1^{-1} M_2 P = \mathrm{diag}\bigl(-2,\; -2 - 9\varepsilon - 3 S_\varepsilon,\; 2 - 9\varepsilon + 3 S_\varepsilon\bigr).$$
- **Correction**: The $(3, 3)$ diagonal entry is missing a minus sign on the leading constant term; the true entry is $-2 - 9\varepsilon + 3 S_\varepsilon$ (matching the trace $\mathrm{tr}(M_1^{-1} M_2) = 4 + (-5 - 18\varepsilon) + (-5) = -6 - 18\varepsilon$ and the third column of $P^T M_2 P = (P^T M_1 P)(P^{-1} M_1^{-1} M_2 P)$).
- **Formalization**:
  - Disproof of the printed identity (for every $\varepsilon > 0$, proved under standard Lean axioms): `Papers.arxiv_2102_04493.deformedAutoTetraploid_printed_diag_M2_false` in `Papers/arxiv_2102_04493/AutoTetraploid.lean`.
  - Corrected identity (for every $\varepsilon > 0$): `Papers.arxiv_2102_04493.deformedAutoTetraploid_diag_M2` in `Papers/arxiv_2102_04493/AutoTetraploid.lean`.
- **Impact**: Purely local typographical slip; all subsequent matrix identities in Example `` (lines 1385–1429) and the conclusion that $T_\varepsilon$ is an evolution algebra for every $\varepsilon > 0$ hold verbatim as stated.

## Source & Attribution

- **Title**: *Determining when an algebra is an evolution algebra*
- **Author(s)**: Miguel D. Bustamante, Pauline Mellon, M. Victoria Velasco
- **Copyright**: Copyright © 2020–2021 Miguel D. Bustamante, Pauline Mellon, M. Victoria Velasco (source TeX sets `\copyrightyear{2019}`)
- **Source**: https://arxiv.org/abs/2102.04493 (`arXiv:2102.04493v1`); DOI: https://doi.org/10.3390/math8081349; *Mathematics* 2020, 8, 1349
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, theorems, propositions, lemmas, corollaries, remarks, and genetic-algebra examples of Bustamante, Mellon, and Velasco (`arXiv:2102.04493v1`). All declarations live in `namespace Papers.arxiv_2102_04493`, built on canonical shared carriers (`EvolutionAlgebra.IsEvolutionAlgebra`, `NonAssocAlgebra.annihilator`, `Matrix.IsDiagonalizable`, `Matrix.IsSimultaneouslyDiagonalizable`, `Matrix.IsSimultaneouslyDiagonalizableByCongruence`, and `TauCeti.Complexification`), and are proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers/arxiv_2102_04493.lean`: Top-level umbrella re-exporting all paper modules.
- `Papers/arxiv_2102_04493/Defs.lean`: Multiplication structure matrices (Definition ``), diagonal characterization of natural bases (Proposition ``), change-of-basis congruence formulas, complexification of real non-associative algebras (`AlgComplexification`), two-sided ideal and annihilator quotients (including preservation of the evolution-algebra property), baric algebras, and symmetric structure-matrix models.
- `Papers/arxiv_2102_04493/Characterization.lean`: Main SDC characterization (Theorem ``), real-to-complex reduction (Theorem ``, Corollary ``), paper-facing review of the complex SDC solution (Subsection 2.1: Proposition ``, Remark ``, Theorem ``, Corollary ``, Theorem ``), and annihilator-based criteria (Subsection 2.2: Lemma ``, Theorem ``, Corollary ``, Theorem ``, Remark ``).
- `Papers/arxiv_2102_04493/Examples.lean`: Section 3 Example ``, Remark `` (showing `A / Ann(A)` being an evolution algebra is not sufficient for `A` to be one), Example `` (gametic algebra for simple Mendelian inheritance), Example `` (deformed Mendelian inheritance), and the unlabelled 3-dimensional deformed Mendelian example with nonzero annihilator.
- `Papers/arxiv_2102_04493/AutoTetraploid.lean`: Section 3 Example `` (gametic algebra for auto-tetraploid inheritance, including the witness that pairwise commutativity alone is insufficient in Theorem ``) and Example `` (deformed auto-tetraploid inheritance, including the corrected diagonalization identity and formal disproof of the printed sign discrepancy at line 1363).

Supporting reusable linear-algebra theory (simultaneous diagonalization by similarity and by congruence, linear pencils, maximum pencil rank, and rank-deficient block reduction) is proved under standard Lean axioms in `PaperLib/LinearAlgebra/Diagonalizable/SimultaneousSimilarity.lean` and `PaperLib/LinearAlgebra/Diagonalizable/SimultaneousCongruence.lean`.

## Scope

Every compiled mathematical definition, lemma, proposition, theorem, corollary, remark, and example in Sections 2–3 of `arXiv_Final_Revised_Version-MB-PM-VV-886888.tex` (`arXiv:2102.04493v1`) is formalized. Section 4 (*Conclusions and Discussion*) is prose-only and introduces no additional mathematical claims. One repairable sign typo in a displayed similarity diagonalization in Example `` (line 1363) is formally disproved and repaired; see `## Formalization Notes`.
