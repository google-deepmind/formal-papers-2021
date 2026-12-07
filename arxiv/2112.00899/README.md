# On the Enumeration of Integer Tetrahedra (`arXiv:2112.00899v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. Every compiled mathematical definition, lemma, proposition, and theorem in `arXiv:2112.00899v1` (`arXiv:2112.00899`, submitted `2021-12-01`) holds unconditionally as stated.

## Source & Attribution

- **Title**: *On the enumeration of integer tetrahedra*
- **Author(s)**: James East, Michael Hendriksen, Laurence Park
- **Copyright**: Copyright © 2021 James East, Michael Hendriksen, Laurence Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.00899 (`arXiv:2112.00899` / `arXiv:2112.00899v1`, submitted 2021-12-01); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, constructions, lemmas, propositions, theorems, remarks, and witness graphs in `tetrahedra.tex` (`arXiv:2112.00899v1`, up to `\end{document}` at line 3531), verified with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom or external axioms.

- **Unconditional mathematical results**: all proved theorems, lemmas, propositions, and exact small-parameter evaluations hold unconditionally under standard Lean axioms.
- **Open conjectures**: open conjectures and empirical asymptotic hypotheses from the source paper (`Conj3dAdd5`, `ConjStableColumn`, `ConjAsympTn`, `ConjAsympCardTn`, `ConjAsympTd`, `ConjAsympRhoN`, `ConjAsympRhoD`, `ConjAsympTnViaRho`, `ConjAsympTdViaRho`) are formalized as explicit `Prop` predicates rather than axioms, together with unconditional proofs of the implications linking them (`conjAsympTn_iff_conjAsympCardTn`, `conjAsympTnViaRho_of_rhoN_muN`, `conjAsympTdViaRho_of_rhoD_muD`).
- **Large computational tables and plots**: externally computed C tables and plots (`Tables 1–8`, `Figures 8–19`, `Figures 21–26`) are out of scope except where exact values or mathematical conjectures are stated (`tn_six`–`tn_twelve`, `tnd_eight_one`, `tnd_eleven_two`, `stableColumnSeq_first_twentyFour`, `stableFailureGraph29`).

## Modules

| Module | Main Contents | Source Reference |
|:--- |:--- |:--- |
| [Triangles.lean](Papers/arxiv_2112_00899/Triangles.lean) | Euclidean `IntegerTriangle`, congruence quotients, Honsberger's theorem, diameter count, altitude bounds | Section 1, Section 4.3 () |
| [K4Graphs.lean](Papers/arxiv_2112_00899/K4Graphs.lean) | Euclidean `IntegerTetrahedron`, `K4EdgeGraph`, `S₄` action, affine-isometry rigidity, `D₃ ≃* S₄` | Sections 2 and 3.1 () |
| [Realization.lean](Papers/arxiv_2112_00899/Realization.lean) | Predicates `(T1)`–`(T6)` and `(T1')`, folding and Cayley–Menger realization, orbit bijections, example witnesses | Section 2 (, Figures , , , ) |
| [Burnside.lean](Papers/arxiv_2112_00899/Burnside.lean) | Counts `tn`, `tn'`, `td`, `td'`, `tnd`, `tnd'`, Burnside formulas, `3`-cycle and `4`-cycle formulas, `6 ≤ n ≤ 12`, chirality at `n = 15` | Section 2 (, , , Table 1) |
| [DiameterBounds.lean](Papers/arxiv_2112_00899/DiameterBounds.lean) | Perimeter–diameter and edge bounds, extremal/thin families, max face-perimeter bounds, `24`-tuple orbit list, `2 * (6d - n) ≤ d` realizability | Section 3.1 (, ), Section 4.3 (`stableFailureGraph29`) |
| [MaxDiameter.lean](Papers/arxiv_2112_00899/MaxDiameter.lean) | Sum decompositions, base-marked triangle algorithm, exact formulas for `n = 3d + 3` and `n = 3d + 4`, `Conj3dAdd5` | Section 1, Section 3.1 (`\ref{a:I}`–`\ref{a:IV}`), Section 4.2 (, ) |
| [StableColumns.lean](Papers/arxiv_2112_00899/StableColumns.lean) | Stable column sequence `a_k`, nearest-integer formulas, Burnside deviation tuples, unconditional stabilization for `2 * k ≤ d`, `(29, 146)` witness, `ConjStableColumn` | Section 4.3 (, ) |
| [Asymptotics.lean](Papers/arxiv_2112_00899/Asymptotics.lean) | Exact parameter nonemptiness, extrema/ratios (`muN`, `dStarN`, `rhoN`, `muD`, `nStarD`, `rhoD`), Burnside sandwich bounds, asymptotic conjectures and equivalences | Sections 1, 4.1 (, ), and 4.4 |

See `## Formalization Notes` for formalization notes (`None.`).
