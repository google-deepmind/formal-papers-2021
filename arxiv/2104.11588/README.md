# Coefficients of the Inverse of Functions for the Subclass of $\mathcal{U}(\lambda)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Milutin Obradović and Nikola Tuneski, *Coefficients of the inverse of functions for the subclass of the class $\mathcal{U}(\lambda)$* (`arXiv:2104.11588`, `arXiv:2104.11588v1`, dated `2021-04-22`), anchored to `main.tex`.

## Formalization Notes

The notes below record statement discrepancies observed when formalizing Milutin Obradović and Nikola Tuneski, *Coefficients of the inverse of functions for the subclass of the class $\mathcal{U}(\lambda)$* (`arXiv:2104.11588`, `arXiv:2104.11588v1`, dated `2021-04-22`, `main.tex`) under standard Lean axioms.

Both main theorem statements (Theorem 1 and Theorem 2) and all numbered equations (`(1)`–`(11)`) hold verbatim without additional hypotheses or weakened conclusions.

### 1. Auxiliary algebraic identity in the proof of Theorem 1 (`main.tex`, line 205)

- **Source location**: `main.tex` (`arXiv:2104.11588`, `arXiv:2104.11588v1`, dated `2021-04-22`), proof of Theorem 1, lines 204–205.
- **Printed statement**: To justify $0 \le t \le \lambda$ for $t = \lvert (1 + \lambda) c_2 - \lambda c_1^2 \rvert$, line 205 prints
  $$|(1+\lambda)c_{2}-\lambda c_{1}^{2}| \le  (1+\lambda)|c_{2}| + \lambda |c_{1}|^{2} \le  (1+\lambda)(1-|c_1|^2) + \lambda |c_{1}|^{2} = \lambda.$$
- **Note**: Expanding the penultimate expression gives
  $$(1+\lambda)(1-|c_1|^2) + \lambda |c_1|^2 = 1 + \lambda - |c_1|^2,$$
  which strictly exceeds $\lambda$ whenever $\lvert c_1 \rvert < 1$. Thus the final equality $= \lambda$ does not hold in general under the standing assumptions of Theorem 1.
- **Compiling Lean counterexample on genuine carriers**: `Papers.arxiv_2104_11588.interiorSubordExample_schwarz_quad_ne_lam` in `Papers/arxiv_2104_11588/ExtremalFunctions.lean` exhibits for every $0 < \lambda \le 1$ the function
  $$f(z) = \frac{z}{(1 - z/2)(1 - \lambda z/2)} \in \mathcal{U}(\lambda)$$
  with Schwarz function $\omega(z) = z/2$ (`c₁ = 1 / 2`, `c₂ = 0`), satisfying every standing and local hypothesis of Theorem 1 (`IsUClass lam f`, `IsSchwarzMap ω`, and $f(z)/z = ((1 - \omega(z))(1 - \lambda\omega(z)))^{-1}$ on `Metric.ball 0 1`), for which
  $$(1+\lambda)(1-|c_1|^2) + \lambda|c_1|^2 = \lambda + \frac{3}{4} \neq \lambda.$$
- **Amended proof step**: The desired bound $t = \lvert (1 + \lambda) c_2 - \lambda c_1^2 \rvert \le \lambda$ itself holds for every subordinated function in $\mathcal{U}(\lambda)$ directly from the first inequality of `(4)` (``, `Papers.arxiv_2104_11588.uClass_subord_norm_quad_le_lam` in `Papers/arxiv_2104_11588/MainTheorems.lean`).

## Source & Attribution

- **Title**: *Coefficients of the inverse of functions for the subclass of the class $\mathcal{U}(\lambda)$* (listed as *Coefficients of the inverse of functions for the subclass of $\mathcal{U}(\lambda)$* in `SOURCE_LICENSE.txt`)
- **Authors**: Milutin Obradović, Nikola Tuneski
- **Copyright**: Copyright © 2021 Milutin Obradović and Nikola Tuneski (retained under the Creative Commons license below)
- **Source**: [https://arxiv.org/abs/2104.11588](https://arxiv.org/abs/2104.11588) (`arXiv:2104.11588`, `arXiv:2104.11588v1`, `math.CV`, publication date `2021-04-22`; staged LaTeX source in `main.tex`)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Per Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of the CC BY 4.0 license ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)), the original source work and this adapted formalization are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2104_11588.lean` and `Papers/arxiv_2104_11588/*.lean`), and `README.md` are an AI-generated adaptation translating and formalizing the mathematical definitions, equations, theorems, and proofs of the preprint into Lean 4. No endorsement by or affiliation with the original authors or licensors is implied.

## Mathematical Scope

Every formalizable compiled definition, auxiliary step, main theorem, and sharpness witness in `main.tex` (`arXiv:2104.11588v1`) is proved in Lean 4 inside `namespace Papers.arxiv_2104_11588` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no custom axioms or megatheorems, and no open-conjecture or external-preprint assumptions:

- **Class $\mathcal{U}(\lambda)$, subordination, and univalence**:
  - Formalizes $\mathcal{U}(\lambda)$ (`IsUClass`) and $\mathcal{U} = \mathcal{U}(1)$ (`IsUClassOne`) via the analytic difference quotient `(dslope f 0 z)⁻¹` on the open unit disc `Metric.ball (0 : ℂ) 1` over canonical `Complex.IsNormalizedAnalytic`, `Complex.IsSchlicht`, `Complex.IsSchwarzMap`, and `Complex.IsSubordinate` carriers, together with equivalences (`isUClass_iff_punctured`, `isUClass_iff_of_le_one`) to the punctured-disc condition $|(z / f(z))^2 f'(z) - 1| < \lambda$.
  - Proves the differential reformulation $z / f(z) - z (z / f(z))' = (z / f(z))^2 f'(z)$ (`IsUClass.inv_dslope_sub_mul_deriv_eq`), the higher-order Schwarz bound bounded by $\lambda |z|^2$ (`IsUClass.norm_inv_dslope_sub_mul_deriv_sub_one_le`), univalence of $\mathcal{U}(\lambda)$ for $0 < \lambda \le 1$ (`IsUClass.isSchlicht`), and convergence of the Taylor series of $f^{-1}$ on $|w| < 1 / 4$ via Koebe's one-quarter theorem (`IsUClass.hasSum_invFunOn_ball_one_fourth`).
  - Establishes equivalence between the two subordination targets $((1 + z)(1 + \lambda z))^{-1}$ and $((1 - z)(1 - \lambda z))^{-1}$ (`isSubordinate_uSubordTarget_iff`).
- **Schur–Carlson bounds and coefficient formulas**:
  - Proves the Schur–Carlson bound $|c_2| \le 1 - |c_1|^2$ for Schwarz maps (`norm_taylorCoeffZero_two_le_of_isSchwarzMap`) and bounded analytic disc maps (`norm_deriv_zero_le_one_sub_norm_sq_of_norm_le_one`), the Carlson inequalities `(4)` (``, `uClass_subord_carlson_bounds`), the series expansions `(8)` (``, `hasSum_inv_one_sub_mul_one_sub_mul`, `hasSum_dslope_sub_one_of_eq_inv_one_sub_mul`, `tsum_taylorCoeffZero_succ_two_eq_div_of_lt_one`), the fourth-order inverse Taylor coefficient relations `(7)` (``, `taylorCoeffZero_localInv_four`), and the Schwarz-parameterized formulas `(9)` and `(10)` (``, ``).
- **Main theorems and sharpness**:
  - **Theorem 1** (`uClass_subord_invTaylorCoeff_bounds`, plus local-inverse, `Function.invFunOn`, and reflected-target versions): for $0 < \lambda \le 1$, $f \in \mathcal{U}(\lambda)$, and $f(z)/z \prec ((1+z)(1+\lambda z))^{-1}$,
    $$|A_2| \le 1 + \lambda, \qquad |A_3| \le 1 + 3\lambda + \lambda^2, \qquad |A_4| \le (1 + \lambda)(1 + 5\lambda + \lambda^2),$$
    with sharpness (`uClass_subord_invTaylorCoeff_sharp`) witnessed by $f_\lambda(z) = z / ((1 - z)(1 - \lambda z))$ and the Koebe function at $\lambda = 1$ (`uClass_subord_invTaylorCoeff_sharp_one`).
  - **Theorem 2** (`uClass_subord_feketeSzego_le`, plus local-inverse, `Function.invFunOn`, and reflected-target versions): for any $\mu \in \mathbb{C}$,
    $$|A_3 - \mu A_2^2| \le \lambda + |1 - \mu|(1 + \lambda)^2,$$
    with sharpness for $0 \le \mu \le 1$ (`uClass_subord_feketeSzego_sharp`) witnessed by $f_\lambda$.
- **Proof-step formalization note**: An auxiliary algebraic simplification on line 205 of `main.tex` inside the proof of Theorem 1 is documented with a compiling genuine-carrier witness and repaired proof step in `## Formalization Notes`.

## Module Structure & Source Mapping

| Module | `main.tex` coverage | Summary |
|:--- |:--- |:--- |
| [`Papers/arxiv_2104_11588.lean`](Papers/arxiv_2104_11588/) | Full paper umbrella | Re-exports all formalization modules |
| [`Defs.lean`](Papers/arxiv_2104_11588/Defs.lean) | Lines 57–95, 118–122, 231 (``, ``, ``, ``, ``) | $\mathcal{U}(\lambda)$ and $\mathcal{U}$ predicates, subordination targets, $f_\lambda$, and `invTaylorCoeff` API |
| [`InverseCoeffs.lean`](Papers/arxiv_2104_11588/InverseCoeffs.lean) | Lines 95, 111, 114–131, 156–167 (``–``, ``, ``) | Schur–Carlson inequality, $A_2, A_3, A_4$ inverse formulas, and geometric-product series |
| [`SubordinationBounds.lean`](Papers/arxiv_2104_11588/SubordinationBounds.lean) | Lines 70, 100–122, 169–178, 191 (``, ``, ``) | Differential reformulation, $\mathcal{U}(\lambda) \subseteq \mathcal{S}$, Carlson bounds, and `(10)` |
| [`ExtremalFunctions.lean`](Papers/arxiv_2104_11588/ExtremalFunctions.lean) | Lines 205, 230–241 (``) | Extremal family $f_\lambda$, Koebe specialization, and interior witness `interiorSubordExample` |
| [`MainTheorems.lean`](Papers/arxiv_2104_11588/MainTheorems.lean) | Lines 138–267 (Theorem 1, Theorem 2, line 205 bound) | Main sharp bounds, Fekete–Szegö inequality, sharpness, and joint domain witnesses |
