# Formalization of "A formula to solve sextic degree equation" (`arXiv:2101.02025v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During the Lean 4 formalization of Rodrigo Jose Martinelli Biglia Andrade, *"A formula to solve sextic degree equation"* (`arXiv:2101.02025v1`, `A_formula_to_solve_sextic_degree_equation.tex`), three minor typographical and omission discrepancies were identified between the printed equations in Section 5 and the underlying algebraic derivation in Section 4. All three are documented below and verified with explicit counterexamples in `Papers/arxiv_2101_02025/Errata.lean`.

### 1. Section 5, Equation (13): Omitted Translation $-a_2/(3a_1)$ and Reversed Sign of $a_2 a_3/(6a_1^2)$ in the Second Cube Root

- **Source text (`A_formula_to_solve_sextic_degree_equation.tex`, lines 248–256)**: Equation (13) writes a root of the sextic associated to the cubic $a_1 x^3 + a_2 x^2 + a_3 x + a_4 = 0$ and quadratic $x^2 + a_5 x + a_6 = 0$ as
  $$x = \sqrt[3]{\left(-\frac{a_2^3}{27a_1^3} + \frac{a_2 a_3}{6a_1^2} - \frac{a_4}{2a_1}\right) + \sqrt{\Delta}} + \sqrt[3]{\left(-\frac{a_2^3}{27a_1^3} - \frac{a_2 a_3}{6a_1^2} - \frac{a_4}{2a_1}\right) - \sqrt{\Delta}} + \frac{-a_5 + \sqrt{a_5^2 - 4a_6}}{2},$$
  where $\Delta = \left(-\frac{a_2^3}{27a_1^3} + \frac{a_2 a_3}{6a_1^2} - \frac{a_4}{2a_1}\right)^2 + \left(\frac{a_3}{3a_1} - \frac{a_2^2}{9a_1^2}\right)^3$.
- **Note**: Passing from the general cubic $a_1 x^3 + a_2 x^2 + a_3 x + a_4 = 0$ ($a_1 \neq 0$) to its depressed form $y^3 + 3 q y - 2 p = 0$ via $x = y - \frac{a_2}{3a_1}$ yields $p = -\frac{a_2^3}{27a_1^3} + \frac{a_2 a_3}{6a_1^2} - \frac{a_4}{2a_1}$ and $q = \frac{a_3}{3a_1} - \frac{a_2^2}{9a_1^2}$. Cardano's formula $y = u + v$ requires $u^3 = p + \sqrt{p^2 + q^3}$ and $v^3 = p - \sqrt{p^2 + q^3}$ with the **same** $p$ (so $+\frac{a_2 a_3}{6a_1^2}$, not $-\frac{a_2 a_3}{6a_1^2}$, inside the second cube root) and with the linear translation $-\frac{a_2}{3a_1}$ included in $x = u + v - \frac{a_2}{3a_1}$. When $a_2 = 0$ (as in the worked example in Subsection 5.1), both discrepancies vanish (`milanezLiteralCPow_eq_corrected_of_a₂_a₅_eq_zero`).
- **Counterexample and formalization**: For $(a_1, a_2, a_3, a_4, a_5, a_6) = (1, 3, 0, 0, -3, 0)$ (where $a_1 \neq 0$ and the compatibility condition $a_2 + a_1 a_5 = 0$ holds), `errata_eq13_general_a2_counterexample` (`Errata.lean`) proves that `milanezLiteralCPow 1 3 0 0 (-3) 0` is not a root of `milanezPoly (3 / 1) 0 (0 / 1) (0 / 1)`. The corrected formula `milanezCorrectedRoot` (`MilanezFormula.lean`) adds $-\frac{a_2}{3a_1}$ and uses $p$ in both cube roots, and `milanezCorrectedRoot_isRoot` proves that all six branches are roots of `milanezPoly (a₂ / a₁) a₆ (a₃ / a₁) (a₄ / a₁)`.

### 2. Section 5, Equation (13): Omitted Compatibility Condition $a_2 + a_1 a_5 = 0$

- **Source text (`A_formula_to_solve_sextic_degree_equation.tex`, lines 258–260)**: States that in Equation (13), "$a_1, a_2, a_3, a_4, a_5, a_6$ are from two equations, one from the third and the other from the second degree", without explicitly restating the coupling constraint between their middle coefficients.
- **Note**: In Section 4 (Equation (9)), the splittable depressed quintic is $(x^2 - a x + b)(x^3 + a x^2 + c x + d) = 0$, whose quadratic and cubic factors share opposite middle coefficients $-a$ and $+a$ so that the $x^4$ term vanishes. Writing the factors in general form $(a_1 x^3 + a_2 x^2 + a_3 x + a_4)(x^2 + a_5 x + a_6) = 0$ ($a_1 \neq 0$) corresponds to $(a, c, d, -a, b) = (a_2/a_1, a_3/a_1, a_4/a_1, a_5, a_6)$, which holds precisely when $a_2 + a_1 a_5 = 0$.
- **Counterexample and formalization**: For $(a_1, a_2, a_3, a_4, a_5, a_6) = (1, 0, 0, 0, -2, 0)$ (where $a_2 = 0$ so the first discrepancy vanishes, but $a_2 + a_1 a_5 = -2 \neq 0$), `errata_eq13_compatibility_counterexample` (`Errata.lean`) proves that `milanezLiteralCPow 1 0 0 0 (-2) 0 = 2`, which is not a root of `milanezPoly 0 0 0 0 = X^6`. Theorem `milanezCorrectedRoot_isRoot` (`MilanezFormula.lean`) includes `ha₁ : a₁ ≠ 0` and `hcompat : a₂ + a₁ * a₅ = 0` explicitly.

### 3. Subsection 5.1, Equation (22): Repeated $+\sqrt{-3/4}$ Inside Both Cube Roots for $x_5$

- **Source text (`A_formula_to_solve_sextic_degree_equation.tex`, lines 331–335)**: Prints the fifth radical root of $x^6 + 2x^3 + 21x^2 - 18x + 51 = 0$ as
  $$x_5 = \frac{1}{2}\left(-1 - \sqrt{3}i\right)\sqrt[3]{-\frac{1}{2} + \sqrt{-\frac{3}{4}}} + \frac{1}{2}\left(-1 + \sqrt{3}i\right)\sqrt[3]{-\frac{1}{2} + \sqrt{-\frac{3}{4}}} + \sqrt{2}i,$$
  with $+\sqrt{-3/4}$ inside the second cube root instead of $-\sqrt{-3/4}$ (contrast Equations (18)–(21) and (23), as well as the trigonometric form $x_5 = \cos(\pi/9) - \sqrt{3}\sin(\pi/9) + \sqrt{2}i$ on line 349).
- **Counterexample and formalization**: Theorem `errata_eq22_x5_counterexample` (`Errata.lean`) proves that $\omega^2 u_0 + \omega u_0 + i\sqrt{2}$ (where $u_0 = \cos(2\pi/9) + i\sin(2\pi/9)$ satisfies $u_0^3 = -\frac{1}{2} + \sqrt{-3/4}$) is not a root of `exampleSextic`. Replacing the second cube root by $v_0 = \cos(2\pi/9) - i\sin(2\pi/9)$ (satisfying $v_0^3 = -\frac{1}{2} - \sqrt{-3/4}$) yields `exampleRadicalRoot 2 true`, which `exampleRadicalRoot_eq_exampleTrigRoot` (`MilanezFormula.lean`) proves equals $\cos(\pi/9) - \sqrt{3}\sin(\pi/9) + i\sqrt{2}$ and `exampleRadicalRoot_isRoot` proves is a root of `exampleSextic`.

## Source & Attribution

- **Title**: *A formula to solve sextic degree equation*
- **Author(s)**: Rodrigo Jose Martinelli Biglia Andrade
- **Copyright**: Copyright © 2021 Rodrigo Jose Martinelli Biglia Andrade (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.02025 (`arXiv:2101.02025v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of `arXiv:2101.02025v1` (`A_formula_to_solve_sextic_degree_equation.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib` and `TauCeti`, without additional axioms or external megatheorems. All declarations are scoped inside `namespace Papers.arxiv_2101_02025` and re-exported by `Papers/arxiv_2101_02025.lean`.

## Module Structure & Paper Correspondence

| Paper Section & Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Galois correspondence) & Section 3, Eqs. (1)–(8), Tables 1–2, Eq. (11) | `Papers/arxiv_2101_02025/MartinelliResolvent.lean` | `galois_intermediate_subgroups`, `depressedQuintic`, `quinticAnsatzOne`, `quinticAnsatzTwo`, `martinelliFactoredExpr`, `martinelliPoly`, `martinelli_quadratic_elimination_ring`, `martinelli_n_sq_elimination_ring`, `martinelli_linear_elimination_ring`, `eval_martinelliPoly_eq_zero_of_factorization`, `pairSumResolvent5`, `martinelliPoly_eq_pairSumResolvent5` |
| Sections 1, 4 & 6, Eqs. (9)–(12) (splittable quintics, Milanez relation, solvability by radicals) | `Papers/arxiv_2101_02025/MilanezRelation.lean` | `splittableQuinticFactor2`, `splittableQuinticFactor3`, `splittableQuintic_prod_eq`, `milanezQuartic`, `milanezPoly`, `HasMilanezRelation`, `martinelliPoly_milanez_factorization`, `crossSumSextic`, `milanezPoly_eq_crossSumSextic`, `eval_milanezPoly_eq_zero_of_add_roots`, `milanezPoly_root_mem_solvableByRad_algClosure` |
| Section 5, Eq. (13) & Subsection 5.1, Eqs. (14)–(23) (Cardano–Milanez formula & worked sextic example) | `Papers/arxiv_2101_02025/MilanezFormula.lean` | `omega`, `cardanoP`, `cardanoQ`, `milanezLiteralCPow`, `milanezCorrectedRoot`, `milanezCorrectedRoot_isRoot`, `exampleSextic`, `exampleSextic_hasMilanezRelation`, `exampleQuinticResolvent_eq`, `exampleRadicalRoot`, `exampleTrigRoot`, `exampleRadicalRoot_isRoot`, `exampleRadicalRoot_eq_exampleTrigRoot`, `exampleTrigRoot_isRoot`, `exampleSextic_eq_prod_trigRoots` |
| Section 5, Eq. (13) & Subsection 5.1, Eq. (22) (counterexamples to source typographical/omission discrepancies) | `Papers/arxiv_2101_02025/Errata.lean` | `errata_eq13_general_a2_counterexample`, `errata_eq13_compatibility_counterexample`, `errata_eq22_x5_counterexample` |
