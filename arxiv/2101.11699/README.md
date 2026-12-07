# Impartial Games with Entailing Moves (`arXiv:2101.11699v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Urban Larsson, Richard J. Nowakowski, and Carlos P. Santos,
*Impartial games with entailing moves* (`arXiv:2101.11699v1`), developed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Section 5 protected-nimber index in the evaluation of $\boldsymbol{7}$ (`Inf_Imp_Jan27.tex`, line 807)**:
   In the step-by-step evaluation of stack $\boldsymbol{7}$, the text writes
   "$S_{\boldsymbol{7}}=\{0\}$, $P_{\boldsymbol{6}}=\mathbb{nim}\setminus\{0,*\}$" instead of $P_{\boldsymbol{7}}=\mathbb{nim}\setminus\{0,*\}$. As stated earlier in the evaluation of $\boldsymbol{6}$ (line 804) and in the Section 5 summary table (lines 842 and 844), $P_{\boldsymbol{6}} = \{0\}$ whereas $P_{\boldsymbol{7}} = \mathbb{nim} \setminus \{0, *\}$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2101_11699.AffineForm.topEntailsStack_six_protected_ne_compl_zero_one` in [TopEntails.lean](Papers/arxiv_2101_11699/TopEntails.lean) proves `(topEntailsStack 6).protectedNimberIndices ≠ {k : ℕ | k ≠ 0 ∧ k ≠ 1}` directly from `topEntailsStack_six_protected` (since $0 \in P_{\boldsymbol{6}}$).
   - **Formalization**: Both `topEntailsStack_six_protected` ($P_{\boldsymbol{6}} = \{0\}$) and `topEntailsStack_seven_protected` ($P_{\boldsymbol{7}} = \{k \mid k \neq 0 \land k \neq 1\}$), matching `topEntails_protected_table`, are verified in [TopEntails.lean](Papers/arxiv_2101_11699/TopEntails.lean).

## Source & Attribution

- **Title**: *Impartial games with entailing moves*
- **Author(s)**: Urban Larsson, Richard J. Nowakowski, Carlos P. Santos
- **Copyright**: Copyright © 2021 Urban Larsson, Richard J. Nowakowski, Carlos P. Santos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.11699 (`arXiv:2101.11699v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, axioms, intermediate lemmas, propositions, theorems, corollaries, examples, observations, and both ruleset case studies in `arXiv:2101.11699v1` (`Inf_Imp_Jan27.tex`) are proved constructively/classically under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s or extra axioms:

- **Section 2 (`AffineForms.lean`, `AffineOrder.lean`)**: short affine literal forms $\mathbb{Np}^\infty$ generated from $\infty$ and $\overline{\infty}$, the outcome diamond $\{\mathscr{L}, \mathscr{N}, \mathscr{P}, \mathscr{R}\}$, conjugation, disjunctive sum (`add?` and totalized `+`) satisfying Axiom 1, preorder and equivalence, checks, quiet forms, Conway forms and games, the Fundamental Theorem and Order-Outcome Bijection, invertibility of Conway games, and comparison theorems.
- **Section 3 (`ImpartialTheory.lean`, `ImpartialExamples.lean`)**: symmetric and affine impartial games $\mathbb{Im}^\infty$, impartial equality $=_{\mathbb{Im}^\infty}$, nimbers $*n$, loony games and uniqueness, moon absorption and idempotence, immediate and protected nimber sets $S_G, P_G$, manoeuvrable forms, the classification theorem (`affineImpartial_values`: every $G \in \mathbb{Im}^\infty$ equals a nimber or $\moon$ modulo $=_{\mathbb{Im}^\infty}$), the Affine Impartial Minimum Excluded Rule (`mexRule_nimber`, `mexRule_moon`), quiet-options nimber corollary, and every Section 3 example and separation in $\mathbb{Np}^\infty$ vs $\mathbb{Im}^\infty$.
- **Sections 1.1 & 4 (`Nimstring.lean`, `NimstringPositions.lean`)**: finite-grid Nimstring ruleset (`Board rows cols`), canonical carry-on encoding into $\mathbb{Im}^\infty$, vertical reflection invariance, completed-top-box reduction, Nimstring mex criteria, and exact formal verification of all concrete Section 1.1 and Section 4 diagrams (`(a)`–`(e) = 0`, `(f)`–`(k) = \moon`, `(l)`–`(n) = *`, `H = *2`, and the winning entailing check in $G + H \in \mathscr{N}$).
- **Sections 1.2 & 5 (`TopEntails.lean`)**: Top Entails stack literal forms $\boldsymbol{n}$, universal protection duality, the slick recurrence (`topEntails_protected_recurrence`, `topEntails_split_recurrence`), the moon-inclusion criterion ($\boldsymbol{n} =_{\mathbb{Im}^\infty} \moon \iff S_{\boldsymbol{n-1}} \cup P_{\boldsymbol{n-1}} \subseteq S_{\boldsymbol{n}}$), and the exact verified table of values, $S_{\boldsymbol{n}}$, and $P_{\boldsymbol{n}}$ for $n = 0, \dots, 12$ (plus the `P_6` vs `P_7` subscript note in `## Formalization Notes`). Section 5's unproved historical citation of West (1996) stack indices ($n = 2403, 2505, 33243$) and the open infinitude problem are noted as external remarks in the text and are not claimed as proved theorems.

## Module Map

| Module | Source Coverage |
|:--- |:--- |
| [AffineForms.lean](Papers/arxiv_2101_11699/AffineForms.lean) | Section 2: literal forms $\mathbb{Np}^\infty$, outcomes, conjugation, disjunctive sum, Axiom 1 |
| [AffineOrder.lean](Papers/arxiv_2101_11699/AffineOrder.lean) | Section 2: preorder/equivalence, checks/quiet/Conway games, Fundamental Theorem, comparison |
| [ImpartialTheory.lean](Papers/arxiv_2101_11699/ImpartialTheory.lean) | Section 3: $\mathbb{Im}^\infty$, nimbers, loony uniqueness, manoeuvrable forms, classification & mex rule |
| [ImpartialExamples.lean](Papers/arxiv_2101_11699/ImpartialExamples.lean) | Section 3: examples and $\mathbb{Np}^\infty$ vs $\mathbb{Im}^\infty$ observations |
| [TopEntails.lean](Papers/arxiv_2101_11699/TopEntails.lean) | Sections 1.2 & 5: Top Entails heaps, slick recurrence, moon-inclusion criterion, $0 \dots 12$ table |
| [Nimstring.lean](Papers/arxiv_2101_11699/Nimstring.lean) | Sections 1.1 & 4: general Nimstring grid model, symmetry, top-box drop, mex criteria |
| [NimstringPositions.lean](Papers/arxiv_2101_11699/NimstringPositions.lean) | Sections 1.1 & 4: literal forms and concrete Nimstring positions `(a)`–`(n)` and `H = *2` |
| [arxiv_2101_11699.lean](Papers/arxiv_2101_11699/) | Umbrella re-export module |
