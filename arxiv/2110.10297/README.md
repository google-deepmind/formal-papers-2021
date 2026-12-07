# Formalization of `arXiv:2110.10297`: On a boundary property of Blaschke products

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arthur A. Danielyan and Spyros Pasias, *On a boundary property of Blaschke products* (`arXiv:2110.10297`).

## Source & Attribution

- **Title**: *On a boundary property of Blaschke products*
- **Author(s)**: Arthur Danielyan, Spyros Pasias
- **Copyright**: Copyright © 2021 Arthur Danielyan, Spyros Pasias (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.10297 (`arXiv:2110.10297v1`); arXiv math.CV (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, lemma, and theorem in `main.tex` (`arXiv:2110.10297`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical carriers (`Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`, `Complex.IsBlaschkeElement`, `Circle`, `Descriptive.IsBoldfaceSigma0`, and `IsGδ`):

- Normalized Lebesgue measure `circleLebesgueMeasure` on `Circle` and boundary-limit / analytic-continuation infrastructure (`Papers/arxiv_2110_10297/Defs.lean` and `PaperLib/Analysis/Complex/InnerFunction/BoundaryExtension.lean`, including Hoffman's analytic continuation theorem for Blaschke products across the complement of the closure of their interior zeros).
- Lindelöf's equivalence (`lindelof_angular_iff_radial`), the singular-inner radial-vs-unrestricted counterexample (`exists_radial_not_unrestricted_hInfty`), Fatou's Theorem A (`theorem_A`), F. Riesz's Theorem B (`theorem_B`), and the Borel $G_{\delta\sigma}$ class of the radial divergence set (`isBoldfaceSigma0_three_not_radialLimit`).
- Herglotz–Carathéodory peak potentials, Fatou's disc-algebra peak-set theorem (`fatou_diskAlgebra_peak_of_isClosed_null`, `fatou_hInfty_peak_of_isClosed_null`), Danielyan's Theorem C (`theorem_C`), and the Lohwater–Piranian corollary (`lohwater_piranian_corollary`).
- Berman's radial-zero and radial-one Blaschke existence theorems (Theorem D; Berman 1985, *Illinois J. Math.* 29, 191–219; Nicolau 1991, *Bull. London Math. Soc.* 23, p. 250) and Nicolau's prescribed radial-limit Blaschke approximation theorem (Theorem E; Nicolau 1991, Proposition on p. 251), proved unconditionally under standard Lean axioms in `PaperLib/Analysis/Complex/InnerFunction/PrescribedRadial.lean`.
- Section 2 positive-measure impossibility remark (`remark_theorem_E_measure_zero`), Theorem D-to-E bridge (`theorem_D_implies_hypotheses_of_theorem_E`), Section 3 Fatou remark (`fatou_remark_for_theorem_E`), Section 3 Steps 1 and 2 (`proof_step_1_unimodular_limit`, `proof_step_2_compl_isOpen`), and both directions of Theorem 1 (`theorem_1_necessity`, `theorem_1_sufficiency`, `theorem_1`).

## Formalization Notes

None.

## Module Map

- `Papers/arxiv_2110_10297.lean`: top-level umbrella module exporting the formalization.
- `Papers/arxiv_2110_10297/Defs.lean`: unit circle Lebesgue measure, radial/angular/unrestricted boundary limits, `HasBoundaryBehaviorOn`, continuous boundary extension, Lindelöf's theorem, singular inner counterexample, Theorem A, Theorem B, and $G_{\delta\sigma}$ radial divergence locus.
- `Papers/arxiv_2110_10297/FatouPotential.lean`: Carathéodory–Herglotz peak potentials, Fatou's disc-algebra peak-set theorem, and closed-null radial oscillators.
- `Papers/arxiv_2110_10297/DanielyanHInfty.lean`: Theorem C (`theorem_C`, `danielyan_hInfty_necessity`, `danielyan_hInfty_sufficiency`) and the Lohwater–Piranian corollary (`lohwater_piranian_corollary`).
- `Papers/arxiv_2110_10297/AuxiliaryResults.lean`: Section 2 Theorems D and E (`theorem_D`, `theorem_E`), the measure-zero remark (`remark_theorem_E_measure_zero`), the Theorem D-to-E bridge (`theorem_D_implies_hypotheses_of_theorem_E`), and the Section 3 Fatou remark (`fatou_remark_for_theorem_E`).
- `Papers/arxiv_2110_10297/MainTheorem.lean`: Section 3 Steps 1 and 2 (`proof_step_1_unimodular_limit`, `proof_step_2_compl_isOpen`), necessity and sufficiency of Theorem 1, and `theorem_1`.
- `PaperLib/Analysis/Complex/InnerFunction/BoundaryExtension.lean`: reusable planar radial/unrestricted boundary limit predicates, $\boldsymbol{\Sigma}^0_2$ unrestricted divergence set, unimodularity of unrestricted inner limits, and Hoffman's Blaschke analytic continuation theorem.
- `PaperLib/Analysis/Complex/InnerFunction/PrescribedRadial.lean`: Berman's radial-zero and radial-one Blaschke existence theorems, Nicolau's prescribed radial-limit Blaschke theorem, joint corollaries, and base-case and sharpness propositions proved under standard Lean axioms.
