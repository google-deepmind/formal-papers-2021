# Formalization of `arXiv:2110.08730v1`: *A general formula to solve quintic equation*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor mathematical and notational discrepancies identified while
formalizing Rodrigo José Martinelli Biglia Andrade, *A general formula to solve quintic
equation*, `arXiv:2110.08730v1` (`General_formula_to_solve_quintic_equation.tex`).

1. **Auxiliary polynomial in Equation (1) (`General_formula_to_solve_quintic_equation.tex:98`)**:
   Equation (1) is written as $(x^2 - kx + n)(x^3 + kx^2 + kx + m) = 0$ (repeating $k$ as the
   linear coefficient of the cubic factor, whereas Equation (2) uses an independent parameter $l$).
   As shown in Table 1 (`General_formula_to_solve_quintic_equation.tex:114`), Equation (1) serves
   as an auxiliary comparison polynomial whose expanded coefficients $(C_2, D_2, E_2, F)$ are
   differenced against $(C, D, E, F)$ from Equation (2) (`auxiliaryCubicFactor` and
   `quadraticFactor_mul_auxiliaryCubicFactor` in [`MartinelliResolvent.lean`](Papers/arxiv_2110_08730/MartinelliResolvent.lean)).

2. **Illustrative root-sum substitution in Equation (3) (`General_formula_to_solve_quintic_equation.tex:134–140`)**:
   Evaluating $x^2 + 3x + 2$ at the sum of its roots $x = -3$ yields $(-3)^2 + 3(-3) + 2 = 2 \neq 0$.
   In Section 3 (`quadratic_test_eval_sum_roots` and `auxiliary_quadratic_identity` in
   [`DerivationAndSplitting.lean`](Papers/arxiv_2110_08730/DerivationAndSplitting.lean)), the author uses this non-zero
   residual to motivate forming the inhomogeneous quadratic relation
   $(C_2 - C)k^2 + (D_2 - D)k + (E_2 - E) = (-k^2 + n + k - C)n$.

3. **Non-vanishing denominator side conditions in Equations (5)–(7) (`General_formula_to_solve_quintic_equation.tex:160–180`)**:
   - Equation (5) divides by $n$, Equation (6) divides by $2k$, and Equation (7) divides by
     $5k^3 + Ck - D$. These rational expressions require $n \neq 0$, $2k \neq 0$, and
     $5k^3 + Ck - D \neq 0$, respectively (for example, when $C = D = E = F = 0$, the quintic
     $x^5 = 0$ has $k = 0$ and $n = 0$).
   - In [`DerivationAndSplitting.lean`](Papers/arxiv_2110_08730/DerivationAndSplitting.lean), both the cleared-denominator
     ring identities (`martinelli_eq6_cleared`, `martinelli_eq7_cleared`, `martinelli_eq8_elimination`,
     and the universal 10-root factorization `martinelliExpandedPoly_eq_prod_pair_sums`) and the
     field-division statements with explicit non-vanishing hypotheses (`martinelli_eq5_field`,
     `martinelli_eq6_field`, `martinelli_eq7_field`, `depressedQuintic_splits_from_martinelli_root`)
     are formalized. For the concrete example $x^5 + x + 3 = 0$, `exampleMartinelliPoly_root_ne_zero`
     and `exampleMartinelliPoly_root_denom_ne_zero` in [`BringJerrardExample.lean`](Papers/arxiv_2110_08730/BringJerrardExample.lean)
     prove that $k \neq 0$, $5k^3 \neq 0$, and $2(k^5 + k) - 3 \neq 0$ hold automatically for every
     resolvent root $k$.

4. **Hypergeometric parameters and convergence radius in Equation (12) (`General_formula_to_solve_quintic_equation.tex:222–224`)**:
   - **Parameter sign in the second ${}_4 F_3$ term**: Equation (12) writes the numerator parameters
     of the second ${}_4 F_3$ series as $(-\frac{9}{20}, \frac{13}{20}, \frac{17}{20}, \frac{21}{20})$
     (`martinelliExampleNum₂` in [`BringJerrardExample.lean`](Papers/arxiv_2110_08730/BringJerrardExample.lean)). In the
     classical Bring–Jerrard / Glasser–Birkeland hypergeometric root representation for
     $x^5 + x + 3 = 0$, the first parameter is $+\frac{9}{20}$ so that the four numerator
     parameters form an arithmetic progression of step $\frac{1}{5}$.
   - **Analytic continuation outside the unit disk**: Equation (12) evaluates three ${}_4 F_3$
     functions at $z = -\frac{253125}{256}$. Because $\lvert z \rvert = \frac{253125}{256} > 988 > 1$
     exceeds the unit radius of convergence of ${}_4 F_3$, the raw hypergeometric power series do
     not converge at $z = -\frac{253125}{256}$ (proved formally in
     `not_summable_martinelliExampleHypergeomTerm₁` in [`BringJerrardExample.lean`](Papers/arxiv_2110_08730/BringJerrardExample.lean));
     Equation (12) therefore holds only via analytic continuation of ${}_4 F_3$ outside the unit
     disk.

5. **Remark on solvability by radicals in Section 6 (`General_formula_to_solve_quintic_equation.tex:233–236`)**:
   Although the abstract states that splitting a quintic into quadratic and cubic factors solves
   any quintic equation by radicals, Section 6 notes that computing the splitting parameter
   $k = r_i + r_j$ requires solving the degree-10 resolvent Equation (9), which is in general not
   solvable by radicals (consistent with the Abel–Ruffini theorem reviewed in Section 2).

## Source & Attribution

- **Title**: *A general formula to solve quintic equation*
- **Author(s)**: Rodrigo José Martinelli Biglia Andrade
- **Copyright**: Copyright © 2021 Rodrigo José Martinelli Biglia Andrade (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.08730 (`arXiv:2110.08730v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Rodrigo José Martinelli Biglia Andrade's
preprint *A general formula to solve quintic equation* (`arXiv:2110.08730v1`), proved entirely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero custom axioms.

All declarations are isolated inside `namespace Papers.arxiv_2110_08730` and exported via
[Papers/arxiv_2110_08730.lean](Papers/arxiv_2110_08730/).

## Module Map

| Module | Source Sections & Equations | Main Formalized Results |
|:--- |:--- |:--- |
| [`MartinelliResolvent.lean`](Papers/arxiv_2110_08730/MartinelliResolvent.lean) | Sections 3–4; Eqs. (1), (2), (8), (9); Tables 1–2 | Definitions of `depressedQuintic`, `quadraticFactor`, `cubicFactor`, `auxiliaryCubicFactor`, `martinelliFactoredPoly`, and `martinelliExpandedPoly`; coefficient-matching equivalences (`quadraticFactor_mul_cubicFactor`, `quadraticFactor_mul_auxiliaryCubicFactor`, `depressedQuintic_eq_quadraticFactor_mul_cubicFactor_iff`); equality of factored and expanded degree-10 resolvents (`martinelliFactoredPoly_eq_martinelliExpandedPoly`). |
| [`DerivationAndSplitting.lean`](Papers/arxiv_2110_08730/DerivationAndSplitting.lean) | Section 3; Eqs. (3)–(8) | Step-by-step algebraic elimination (`quadratic_test_eval_sum_roots`, `auxiliary_quadratic_identity`, `martinelli_eq4_cleared`, `martinelli_eq4_field`, `martinelli_eq5_field`, `martinelli_eq6_cleared`, `martinelli_eq6_field`, `martinelli_eq7_cleared`, `martinelli_eq7_field`, `martinelli_eq8_elimination`); forward root membership (`eval_martinelliExpandedPoly_eq_zero_of_factorization`); complete 10-root factorization into pairwise root sums $\prod_{0 \le i < j \le 4} (X - (r_i + r_j))$ (`martinelliExpandedPoly_eq_prod_pair_sums`); quadratic–cubic splitting of any depressed quintic over a field from a resolvent root (`depressedQuintic_splits_from_martinelli_root_unit`, `depressedQuintic_splits_from_martinelli_root`, `root_depressedQuintic_iff_of_martinelli_root`). |
| [`BringJerrardExample.lean`](Papers/arxiv_2110_08730/BringJerrardExample.lean) | Section 5; Eqs. (10)–(13) | Specialization to $x^5 + x + 3 = 0$ (`exampleQuintic`, `exampleMartinelliPoly`); non-degeneracy and explicit quadratic–cubic splitting (`exampleMartinelliPoly_root_ne_zero`, `exampleMartinelliPoly_root_denom_ne_zero`, `exampleQuintic_eq_mul_of_martinelli_root`); real resolvent root localization $k_* \in (2.083759, 2.083760)$ (`exists_real_root_exampleMartinelliPoly`); unique real quintic root in $(-1.133, -1.1329)$ (`exists_unique_real_root_exampleQuintic`) and non-real complex root sum structure (`complex_roots_exampleQuintic_nonreal_sum`); generalized hypergeometric ${}_p F_q$ series and divergence of the raw ${}_4 F_3$ power series at $z = -253125/256$ (`not_summable_martinelliExampleHypergeomTerm₁`). |

## Mathematical & Source Notes

- **Canonical carriers**: Polynomials and rational-function identities are formalized over
  Mathlib's `Polynomial R`, `MvPolynomial (Fin 4) ℤ`, `FractionRing`, `ℝ`, `ℂ`, and
  `ascPochhammer` / `FormalMultilinearSeries`.
- **Minor source discrepancies**: See `## Formalization Notes` for non-vanishing side
  conditions in Eqs. (5)–(7), the $-9/20$ vs $+9/20$ parameter sign and analytic-continuation
  domain ($\lvert z \rvert = 253125/256 > 1$) in Eq. (12), and the Section 6 remark on radical
  solvability.
