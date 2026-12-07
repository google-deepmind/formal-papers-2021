# Knödel Walks in a Böhm–Hornik Environment (`arXiv:2111.02181`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helmut Prodinger, *Knödel walks in a Böhm–Hornik environment*
(`arXiv:2111.02181`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no external megatheorems or conjecture axioms.

## Source & Attribution

- **Title**: *Kn\"odel walks in a B\"ohm-Hornik environment*
- **Author(s)**: Helmut Prodinger
- **Copyright**: Copyright © 2021 Helmut Prodinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02181 (`arXiv:2111.02181v3`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

This formalization covers every mathematical definition, construction, recursion, algebraic closed
form, coefficient extraction, and asymptotic theorem in `main.tex`
(Sections 1–4; Section 5 is a prose conclusion summarizing the results):

- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Errata**: Three repairable intermediate coefficient-extraction slips in Section 3 are documented
  with explicit counterexamples and proved repairs in [Formalization Notes](#formalization-notes). Every downstream
  claim in Sections 3 and 4 is proved as stated.

## Module Map

All declarations live in `namespace Papers.arxiv_2111_02181` and are re-exported by the root
umbrella [`Papers/arxiv_2111_02181.lean`](Papers/arxiv_2111_02181/).

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| [`Model.lean`](Papers/arxiv_2111_02181/Model.lean) | Sections 1–2 | `Item`, `BinConfig`, `KbhState`, `binParityEquiv`, `stepWeight`, `reachProb`, `upperGF`–`extraQGF`, `upperEval`–`extraQEval`, all 10 single-step recursions, 18 explicit low-degree coefficients |
| [`BruteForce.lean`](Papers/arxiv_2111_02181/BruteForce.lean) | Section 2 | `upperEvenBivarGF`–`lowerOddBivarGF`, `upperEvenAnalytic`–`lowerOddAnalytic`, `bruteDenomD`, `bruteRadW`, `bruteRootS1`–`bruteRootS4`, `upperEval_zero_closed_form`, `lowerEval_zero_closed_form`, `bruteDenomM`, four explicit bivariate closed forms, `bruteForce_nonvacuity_benchmark` |
| [`DoubleStep.lean`](Papers/arxiv_2111_02181/DoubleStep.lean) | Section 3 | `EvenState`, `doubleStepWeight`, `doubleStepWeight_eq_sum_stepWeight`, `evenUpperGF`–`evenExtraQGF`, `evenUpperEval`–`evenExtraQEval`, Section 2 bridges, all 6 double-step recursions |
| [`DoubleStepKernel.lean`](Papers/arxiv_2111_02181/DoubleStepKernel.lean) | Section 3 | `evenBivarF`, `evenBivarG`, `evenDenom`, `r1Root`, `r2Root`, `r2Smooth`, quadratic kernel factorization, boundary evaluations `evenUpperEval_zero_eq_r1Root` / `evenLowerEval_zero_eq_r1Root`, coefficient extractions `evenLowerEval_eq` and repaired `evenUpperEval_eq_of_pos` |
| [`DoubleStepSubst.lean`](Papers/arxiv_2111_02181/DoubleStepSubst.lean) | Section 3 | `zSubst`, `r2Root_zSubst`, rational bivariate closed forms `evenBivarF_zSubst` / `evenBivarG_zSubst`, `evenLowerEval_zSubst`, repaired `evenUpperEval_zSubst_of_pos`, repaired Lagrange–Bürmann extraction `coeff_subst_zSubstSeries`, odd-step probabilities (`reachProb_odd_upper_add_one`, `reachProb_odd_lower_two_mul`, `reachProb_odd_extraP`), and Section 3 errata counterexamples |
| [`Asymptotics.lean`](Papers/arxiv_2111_02181/Asymptotics.lean) | Section 4 | `stateIndex`, `expectedEndIndex`, `expectedEndEval`, `expectedEndEval_eq_tsum`, `expectedEndEval_zSubst`, `expectedEndEval_eq_deriv`, `expectedEndEval_eq_closed_form`, symmetric `α = 1/2` formulas (`r2Root_half`, `r2Smooth_half_expansion`, `expectedEndEval_half`, `expectedEndEval_half_isEquivalent`, `neg_one_pow_mul_choose_neg_three_halves_isEquivalent`, `expectedEndIndex_half_isEquivalent`), general local singular equivalences (`one_sub_r2Smooth_isEquivalent`, `expectedEndEval_zSubst_isEquivalent`, `expectedEndEval_isEquivalent`), and main Flajolet–Odlyzko theorem `expectedEndIndex_isEquivalent` |

## Formalization Notes

Source pinned to `main.tex` (`arXiv:2111.02181`, Helmut Prodinger,
*Knödel walks in a Böhm–Hornik environment*, 2021).

All three discrepancies below are repairable algebraic/index slips in intermediate coefficient
extraction formulas in Section 3. Every downstream result in Section 3 (odd-step formulas) and
Section 4 (expected ending index and Flajolet–Odlyzko asymptotics) holds as stated and is proved
in full under standard Lean axioms.

### 1. Missing index guard `j ≥ 1` in `[u^j] F(u)` (`main.tex`, lines 743–749)

- **Printed statement (`main.tex`, lines 743–749)**:
  $$[u^j] F(u) = -r_2^{j+1}\frac{r_2 z^2\beta^3\alpha g_0 - z\alpha^2 + z^2\alpha^2\beta^2 g_0 + 1}{z\alpha\beta(-1+z\alpha^2)} - r_2^j \frac{z\beta^2 g_0}{-1+z\alpha^2}.$$
- **Discrepancy**: From `main.tex`, lines 717–719, using $r_1 = 1/r_2$ (so
  $1/(u - r_1) = -r_2/(1 - u r_2)$), the cancelled expression for $F(u)$ decomposes as
  $$F(u) = -\frac{r_2 z^2\beta^3\alpha g_0 - z\alpha^2 + z^2\alpha^2\beta^2 g_0 + 1}{z\alpha\beta(-1+z\alpha^2)}\frac{r_2}{1-u r_2} - \frac{z\beta^2 g_0}{-1+z\alpha^2}\frac{u r_2}{1-u r_2}.$$
  Expanding in powers of $u$ gives $[u^j]\bigl(-u r_2 / (1 - u r_2)\bigr) = -r_2^j$ for $j \ge 1$,
  but $0$ for $j = 0$. Thus the printed right-hand side holds for all `j ≥ 1`, yet fails at `j = 0`
  where it adds the extraneous term `-z\beta^2 g_0 / (-1 + z\alpha^2)` to `f_0(z)`.
- **Counterexample (`Papers.arxiv_2111_02181.erratum_coeff_upper_even_zero_ne`)**:
  At `α = 1/3`, `v = 1/5`, `z = z(v) = 45/77`, `j = 0`, we have `evenUpperEval (1/3) (45/77) 0 = 385/248`,
  whereas the printed formula evaluates to `407/248`.
- **Repair**:
  - For `j = 0`: `Papers.arxiv_2111_02181.evenUpperEval_zero_eq_r1Root`.
  - For `j ≥ 1`: `Papers.arxiv_2111_02181.evenUpperEval_eq_of_pos`.

### 2. Dropped factor `(v\alpha + \beta)` and shifted power of `v` in `[u^j] F` under substitution (`main.tex`, lines 777–781)

- **Printed statement (`main.tex`, lines 777–781)**:
  $$[u^j] F = \frac{v^j(\alpha+v\beta)(v\alpha+\beta)}{\beta\alpha(1-v)(v^2+v+1)} + \frac{v^{j+1}}{\alpha(1-v)(v^2+v+1)}.$$
- **Discrepancy**: Expanding the paper's own (correct) bivariate generating function on lines 771–772,
  $$F(u, z(v)) = \frac{(u v^3\beta + \alpha + v\beta)(v\alpha + \beta)}{\beta\alpha(1-uv)(1-v)(v^2+v+1)},$$
  gives `[u^0] F = (\alpha + v\beta)(v\alpha + \beta) / (\beta\alpha(1-v)(v^2+v+1))`, and for `j ≥ 1`:
  $$[u^j] F = \frac{v^j(\alpha+v\beta)(v\alpha+\beta)}{\beta\alpha(1-v)(v^2+v+1)} + \frac{v^{j+2}(v\alpha+\beta)}{\alpha(1-v)(v^2+v+1)}.$$
  The printed second term omits the factor `(v\alpha + \beta)`, writes `v^{j+1}` instead of
  `v^{j+2}`, and omits the condition `j ≥ 1`.
- **Counterexample (`Papers.arxiv_2111_02181.erratum_coeff_upper_even_one_zSubst_ne`)**:
  At `α = 1/3`, `v = 1/5`, `j = 1`, we have `evenUpperEval (1/3) (zSubst (1/3) (1/5)) 1 = 407/1240`,
  whereas the printed right-hand side evaluates to `107/248`.
- **Repair**:
  - For `j = 0`: `Papers.arxiv_2111_02181.evenUpperEval_zSubst_zero`.
  - For `j ≥ 1`: `Papers.arxiv_2111_02181.evenUpperEval_zSubst_of_pos`.

### 3. Exponent `N` vs `N - 1` in Cauchy / Lagrange–Bürmann coefficient extraction (`main.tex`, lines 789–792)

- **Printed statement (`main.tex`, lines 789–792)**:
  $$[z^N] H(z(v)) = [v^N]\, \alpha\beta(1 - v^2)(\alpha + \beta v)^N(\beta + \alpha v)^N H(v).$$
- **Discrepancy**: For `z(v) = v / \bigl((\alpha + \beta v)(\beta + \alpha v)\bigr)`, differentiating
  yields
  $$\frac{dz}{dv} = \frac{\alpha\beta(1 - v^2)}{(\alpha + \beta v)^2(\beta + \alpha v)^2}.$$
  Line 790 omits the squares on the two linear factors in the denominator of `dz / dv`.
  Multiplying by `1 / z^{N+1} = (\alpha + \beta v)^{N+1}(\beta + \alpha v)^{N+1} / v^{N+1}`
  cancels two powers rather than one, leaving exponent `N - 1` (for `N ≥ 1`) instead of `N`:
  $$[z^N] H(z) = [v^N]\, \alpha\beta(1 - v^2)(\alpha + \beta v)^{N-1}(\beta + \alpha v)^{N-1} H(z(v)).$$
- **Counterexample (`Papers.arxiv_2111_02181.erratum_cauchy_extract_N_eq_one_ne`)**:
  At `α = 1/3`, `N = 1`, and `H = evenUpperGF (1/3) 0`, we have `[z^1] H(z) = 5/9`, whereas the
  printed right-hand side evaluates to `20/81`.
- **Repair**: `Papers.arxiv_2111_02181.coeff_subst_zSubstSeries` proves the exact identity for all
  `N ≥ 1` and every formal power series `H ∈ ℝ⟦X⟧` with `α : ℝ` satisfying `α * (1 - α) ≠ 0`.
