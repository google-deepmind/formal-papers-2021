# The Partial Derivative of Okamoto's Functions with Respect to the Parameter

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Nathan Dalaklis, Kiko Kawamura, Tobey Mathis, and Michalis Paizanis**,
*The partial derivative of Okamoto's functions with respect to the parameter*,
[`arXiv:2110.11555v2`](https://arxiv.org/abs/2110.11555).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer strictly to compiled statements in
`Draft-Okamoto-partial_derivative.tex` (`arXiv:2110.11555v2`).

### 1. Unlabelled Partial-Derivative Formula on Line 270 (Section 2)

- **Source location**: `Draft-Okamoto-partial_derivative.tex` (`arXiv:2110.11555v2`), Section 2,
  line 270 (unlabelled display equation immediately preceding `` on line 274).
- **Note**: In the unlabelled display formula
  $\partial_a F_a(x) = s(\varepsilon_1(x)) + \sum_{n=1}^{\infty} a^{n - I_1(1, n)}(1 - 2a)^{I_1(1, n)} q(\varepsilon_{n+1}(x))$,
  the $n = 0$ term $q(\varepsilon_1(x))$ is differentiated to $s(\varepsilon_1(x))$, whereas the
  $n \ge 1$ summands leave the $a$-dependent product $a^{n - I_1(1, n)}(1 - 2a)^{I_1(1, n)}$
  undifferentiated instead of applying the product rule. When $a = 1/3$ and $x = 1/9$
  ($\varepsilon_1 = 0$, $\varepsilon_2 = 1$, $\varepsilon_k = 0$ for $k \ge 3$), $F_a(1/9) = a^2$ has
  exact partial derivative $\partial_a F_a(1/9)\big|_{a=1/3} = 2/3$, whereas the line-270
  expression evaluates to $s(0) + (1/3)^1 (1 - 2/3)^0 q_{1/3}(1) = 1/9 \neq 2/3$. Notably, the
  subsequent equation `` (line 275) restores the full product-rule derivative.
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2110_11555.not_line270_formula_at_one_ninth` in
    [`KobayashiSeries.lean`](Papers/arxiv_2110_11555/KobayashiSeries.lean).
  - Amended statements: `Papers.arxiv_2110_11555.hasDerivAt_okamotoFun_param` and
    `Papers.arxiv_2110_11555.hasDerivAt_okamotoFun_one_third_series` in
    [`KobayashiSeries.lean`](Papers/arxiv_2110_11555/KobayashiSeries.lean).

### 2. Missing $|t| < 1$ Condition in Theorem 2.1 (Section 2)

- **Source location**: `Draft-Okamoto-partial_derivative.tex` (`arXiv:2110.11555v2`), Section 2,
  Theorem 2.1 (``, lines 305–318).
- **Note**: Theorem 2.1 states that for a self-map $\psi : [0, 1] \to [0, 1]$ and any
  bounded measurable function $g$ on $[0, 1]$, the functional equation
  $F(t, x) - t F(t, \psi(x)) = g(x)$ has a unique bounded solution
  $F(t, x) = \sum_{n=0}^{\infty} t^n g(\psi^{(n)}(x))$, without explicitly assuming $|t| < 1$. At
  $t = 1$ with $\psi(x) = x$ and $g(x) = 1$ (bounded and measurable on $[0, 1]$), the series
  $\sum_{n=0}^{\infty} 1^n \cdot 1$ diverges and the functional equation $F(1, x) - F(1, x) = 1$
  has no bounded solution (evaluating at $x = 0$ gives $0 = 1$).
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2110_11555.not_yamaguti_hata_at_one` in
    [`KawamuraFunction.lean`](Papers/arxiv_2110_11555/KawamuraFunction.lean).
  - Amended theorem: `Papers.arxiv_2110_11555.yamaguti_hata_unique_bounded_solution` (requiring
    `|t| < 1`) in [`KawamuraFunction.lean`](Papers/arxiv_2110_11555/KawamuraFunction.lean).

## Source & Attribution

- **Title**: The partial derivative of Okamoto's functions with respect to the parameter
- **Authors**: Nathan Dalaklis, Kiko Kawamura, Tobey Mathis, Michalis Paizanis
- **e-Print**: [`arXiv:2110.11555v2`](https://arxiv.org/abs/2110.11555) (`math.CA`, 2021-10-21)
- **Original Copyright & License**: Copyright (c) 2021 the author(s), distributed under the
  [Creative Commons Attribution 4.0 International License (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties.
- **Adaptation Notice**: This Lean 4 formalization is an adapted work translating and formalizing the
  mathematical definitions, statements, and proofs of `arXiv:2110.11555v2` into Lean 4. No
  endorsement by the original authors is implied.

## Scope & Module Mapping

The formalization covers Sections 1–3 of `Draft-Okamoto-partial_derivative.tex` (`arXiv:2110.11555v2`),
isolated inside `namespace Papers.arxiv_2110_11555`:

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: De Rham equations, Takagi & Okamoto's family $F_a$ | [`OkamotoFamily.lean`](Papers/arxiv_2110_11555/OkamotoFamily.lean) | `IsDeRhamSolution`, `takagiFun`, `hata_yamaguti_takagi_formula`, `okamotoFun`, `continuous_okamotoFun`, `surjOn_okamotoFun_Icc`, `okamotoFun_functional_eq_branches` |
| Section 2: Ternary digits, Kobayashi's series & $\partial_a F_a(x)$ | [`KobayashiSeries.lean`](Papers/arxiv_2110_11555/KobayashiSeries.lean) | `ternaryDigit`, `ternaryDigitCount`, `ternaryOneCount`, `kobayashiFun`, `kobayashiFun_eq_okamotoFun`, `analyticAt_okamotoFun_param`, `hasDerivAt_okamotoFun_param`, `hasDerivAt_okamotoFun_one_third_series` |
| Section 2: Kawamura's function $K(x)$, Yamaguti–Hata & nowhere differentiability (Theorems 2.1, 2.4; Prop. 2.2) | [`KawamuraFunction.lean`](Papers/arxiv_2110_11555/KawamuraFunction.lean) | `phiSawtooth`, `kawamuraFun`, `kawamuraFun_one_sub`, `kawamuraFun_functional_eq_branches`, `hasDerivAt_okamotoFun_kawamuraFun`, `yamaguti_hata_unique_bounded_solution`, `continuous_kawamuraFun`, `not_differentiableAt_kawamuraFun` |
| Section 3: Characterization of improper infinite derivatives $K'(x) = \pm\infty$ (Theorem 1.1 / ``) | [`InfiniteDerivatives.lean`](Papers/arxiv_2110_11555/InfiniteDerivatives.lean) | `ternaryScore`, `phiSawtooth_secant_bounds`, `kawamuraFun_right_diff_quot_bounds`, `tendsto_kawamuraFun_right_atTop_iff`, `tendsto_kawamuraFun_left_atTop_iff`, `kawamuraFun_hasPosInfDeriv_iff`, `kawamuraFun_hasNegInfDeriv_iff` |
| Section 3: Digit-1 frequency $p_1(x)$ & measure/dimension of $F$ (Corollaries 3.1, 3.2) | [`MeasureAndDimension.lean`](Papers/arxiv_2110_11555/MeasureAndDimension.lean) | `hasTernaryOneFreq`, `ternaryOneFreq`, `kawamuraFun_hasPosInfDeriv_of_freq_lt`, `kawamuraFun_hasNegInfDeriv_of_freq_gt`, `infiniteDerivSet`, `volume_infiniteDerivSet_eq_zero`, `dimH_infiniteDerivSet_eq_one` |

## Source Notes

See `## Formalization Notes` for two minor formula/hypothesis clarifications in
`Draft-Okamoto-partial_derivative.tex` (`arXiv:2110.11555v2`), accompanied by compiling Lean
counterexamples and sharp amended theorems.
