# Formalization of arXiv:2111.13352v2 — *A unified approach to higher order discrete and smooth isoperimetric inequalities*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This formalization targets **`arXiv:2111.13352v2`** (Kwok-Kun Kwong, *A unified approach to higher
order discrete and smooth isoperimetric inequalities*, `main.tex`). All 15 numbered statements are
formally proved under standard Lean axioms. Below we document the three genuine mathematical
issues in v2 `main.tex`, followed by positive-integer convention clarifications and minor
typographical notes.

---

### 1. Sign `-` before `|S_{m,0}|⁻¹ ∑ ...` for even `m` (Section 5, Remark 1 & Corollary 2)

1. **Source location**: `main.tex`, Section 5, Remark 1 (after Theorem 4) and Corollary 2.
2. **Mathematical explanation**: For even `2 ≤ m ≤ ⌊k/2⌋`, `S_{m,0} < 0`, so dividing
   `0 ≤ 2 S_{m,0} cos²(π/k) (S - 4 tan(π/k) F) - S_{m,0} ‖t - ...‖² + ∑_{l=1}^{m-1} S_{m,l} ‖...‖²`
   by `|S_{m,0}| = -S_{m,0} > 0` yields **`+ |S_{m,0}|⁻¹ ∑ ...`** on the RHS (not `-`). Indeed, for
   `m = 2`, `S_{2,1} = 1 > 0`, matching `(5.4)` (`+ ‖κ + 4 sin²(π/k) z‖²`).
   - In **Remark 1** (`m ≤ ⌊k/2⌋`), at `k = 4, m = 2` on `z = regularKgon 4 2` (`(1, -1, 1, -1)`),
     `LHS = 16` while the printed `-` RHS evaluates to `0` (`16 ≤ 0`, false).
   - In **Corollary 2** (`m < k / 2`), at `k = 6, m = 2` (satisfying `2 < 6 / 2`) on
     `z = regularKgon 6 3` (`(1, -1, 1, -1, 1, -1)`), `LHS = 216` while the printed `-` RHS
     evaluates to `-54` (`216 ≤ -54`, false).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2111_13352/GeometricErrata.lean`):
   - `Papers.arxiv_2111_13352.IsoperimetricErrata.not_remark_even_minus_sign`
   - `Papers.arxiv_2111_13352.IsoperimetricErrata.not_corDiscreteHigher_even_minus_sign`
4. **Sharp amended theorems** (`Papers/arxiv_2111_13352/PolygonalIsoperimetric.lean`):
   - `Papers.arxiv_2111_13352.DiscreteFourier.discrete_higher_isoperimetric_even_upper`
   - `Papers.arxiv_2111_13352.DiscreteFourier.discrete_higher_perimeter_even` (both with `+` sign)

---

### 2. Missing anti-aliasing condition `4 m < k` in Corollary 2 equality characterization (Section 5)

1. **Source location**: `main.tex`, Section 5, Corollary 2 and its proof.
2. **Mathematical explanation**: The proof expands `|ż_ν|² = ∑_{n=-2m}^{2m} c_n ω^{nν}` and
   concludes `c_n = 0` for `0 < |n| ≤ 2m` from *"the uniqueness of Fourier series"*. That deduction
   holds on `ZMod k` **only** when `4m < k` (no modular wrap-around between `n` and `n - k` for
   `-2m ≤ n ≤ 2m`). At the sharp boundary `k = 4m = 8, m = 2` (which satisfies `2 < 8 / 2`),
   `octagonAlias` (with `ż = R₂ + i R₆`) has zero sum, constant side length `√2`, vanishing modes
   on `2 < ν < 6`, and attains exact equality yet is not a single mode `ζ R_ν` (the modes `±2`
   alias via `4 ≡ -4 (mod 8)`).
3. **Compiling Lean counterexample** (`Papers/arxiv_2111_13352/GeometricErrata.lean`):
   - `Papers.arxiv_2111_13352.IsoperimetricErrata.not_corDiscreteHigher_even_eq_iff_k8` (via
     `octagonAlias`)
4. **Sharp amended theorem** (`Papers/arxiv_2111_13352/PolygonalIsoperimetric.lean`):
   - `Papers.arxiv_2111_13352.DiscreteFourier.discrete_higher_perimeter_even_eq_iff` (with sharp
     hypothesis `4 * m < k`)

---

### 3. Positive-orientation-only equality claim for `I₁` in the Introduction

1. **Source location**: `main.tex`, Section 1 (Introduction), statement of `I₁`.
2. **Mathematical explanation**: Inequality `I₁` (`m = 1` of Theorem 4 / Theorem 2) is equivalent
   via Proposition 5 to `‖ż‖² - 4 sin²(π/k) ‖z‖² ≥ 0`, whose equality kernel contains **both**
   modes `R₁` (positively oriented) and `R_{k-1}` (negatively oriented). Positive orientation alone
   only characterizes equality in the weaker inequality Theorem 3 (factor `sin²(π/k)` instead of
   `tan²(π/k)`). On `Fin 4`, the negatively oriented square `regularKgon 4 3` has zero sum and
   attains exact equality `16 = 16` in `I₁`, yet is not `a • regularKgon 4 1`.
3. **Compiling Lean counterexample** (`Papers/arxiv_2111_13352/GeometricErrata.lean`):
   - `Papers.arxiv_2111_13352.IsoperimetricErrata.not_intro_I1_pos_regular_eq_iff`
4. **Sharp amended theorems** (`Papers/arxiv_2111_13352/PolygonalForms.lean`):
   - `Papers.arxiv_2111_13352.DiscreteFourier.discrete_chakerian_tan_eq_iff`
     (`span {R₁, R_{k-1}}` for `tan²` / `I₁`)
   - `Papers.arxiv_2111_13352.DiscreteFourier.discrete_chakerian_sin_eq_iff`
     (`ℂ • R₁` for `sin²` / Theorem 3)

---

### 4. Positive-integer (`ℕ = {1, 2, ...}`) convention and regularity clarifications

Throughout `main.tex`, `m ∈ ℕ` and *"natural number"* mean positive integers (`1 ≤ m`, and `2 ≤ m`
for even `m` in Corollary 2). In Lean 4 (`0 : ℕ`), these lower bounds are made explicit (`1 ≤ m`,
`2 ≤ m`, `1 ≤ k`); `Errata.lean` records explicit `m = 0` checks illustrating why `m = 0` is
excluded (`not_propStab_discrete_two_m_zero`, `not_smoothThm_ineq_m_zero`,
`not_propHigher_equality_m_zero`, `not_chernoff_m_zero_circle_equality_iff`,
`not_remark_coeffSZero_neg_even_m_zero`, `not_thmDiscreteHigher_eq_iff_m_zero`,
`not_corDiscreteHigher_even_m_zero`).

Additionally:
- In **Theorem 1** and **Theorem 5**, equality is stated in arclength `s` as `z(s) = b e^{2π i s / L}`
  (corresponding to `z(t) = b e^{it}` in the rescaled angle `t = 2π s / L`).
- In **Theorem 6**, v2 `main.tex` assumes a smooth closed convex curve; Lean makes explicit the
  strict convexity `∀ θ, 0 < deriv (deriv h) θ + h θ` required for the global normal-angle
  support-function parametrization `γ(θ) = h(θ) n + h'(θ) t`.
- (Note on v1-to-v2 manuscript history: earlier v1-preprint typos—the continuous-domain copy-paste
  in Proposition 4, `C^{l+1}` instead of `C^m` in Theorem 1/Theorem 5, the exponent `2l - 1`
  instead of `2l - 3` in Theorem 1/Theorem 5, and the omitted convexity assumption in Theorem 6—are
  already corrected in v2 `main.tex`.)

---

### Minor Typographical Notes (Non-breaking)

- Introduction prose after Theorem 1 writes `(L / (2π))^{2l - 1}` once in an informal remark,
  whereas Theorem 1, Theorem 5, and Theorem 5's proof all use the correct `(L / (2π))^{2l - 3}`.
- Proposition 4 writes `C_{m,l}` instead of `c_{m,l}` and drops the opening `(` in `(m+1)π/k`.
- Theorem 5's proof writes `1 ≤ |p|, |q| ≤ 2` instead of `1 ≤ |p|, |q| ≤ m`, and omits a factor
  of `2` on the RHS of the area–energy display before `(6.3)`.
- Section 7 omits `(-1)^r` inside two intermediate sums before `(7.5)` and the mixed-area
  display, and writes `2n` instead of `2π` as the upper limit of integration in the mixed-area
  integral.

## Source & Attribution

- **Title**: *A unified approach to higher order discrete and smooth isoperimetric inequalities*
- **Author(s)**: Kwok-Kun Kwong
- **Copyright**: Copyright © 2021 Kwok-Kun Kwong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.13352 (`arXiv:2111.13352v2`); DOI: https://doi.org/10.1112/mtk.12238; London Mathematical Society Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Source file**: `main.tex` (`arXiv:2111.13352v2`)
- **Root umbrella**: `Papers/arxiv_2111_13352.lean` (`Papers.arxiv_2111_13352`)
- **Reused `TauCeti` and `PaperLib` foundations**:
  - `PaperLib.Analysis.Fourier.CyclicPlancherel` (`ZMod.dft`, `ZMod.cyclicTranslate`)
  - `PaperLib.Geometry.Convex.PlanarSupport` (`ConvexBody.planarUnitVec`, `ConvexBody.planarTangentVec`, `ConvexBody.planarSupportCurve`, `ConvexBody.IsPlanarSupportFun`)
  - `TauCeti.Analysis.Fourier.FourierCoeffOn`, `TauCeti.Analysis.Fourier.AreaEnergy`, and `TauCeti.Analysis.Green.Examples.CurveArea.Jordan` (`TauCeti.signedArea`, `TauCeti.filledHull`, `TauCeti.Contour.jordanSign`)
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero external axioms or open-conjecture hypotheses).

## Mathematical Overview & Highlights

1. **Discrete Fourier Calculus & Higher-Order Wirtinger Theory (`DiscreteFourier.lean`, `DiscreteWirtinger.lean`)**:
   - Bridges `Fin k → ℂ` directly to `ZMod.dft` and `ZMod.cyclicTranslate` via `ZMod.finEquiv`, proving discrete Fourier expansion (`fourier_expansion`), summation by parts (`finInner_cycShiftRight_iterCycDiff_two`), and Parseval's identity for iterated cyclic differences (`finL2Sq_iterCycDiff_eq`) in `Papers.arxiv_2111_13352.DiscreteFourier`.
   - Formalizes the Wirtinger characteristic polynomials `wirtingerQ`, `wirtingerP`, `wirtingerS`, coefficient sign laws (`coeffS_zero_pos_of_odd`, `coeffS_zero_neg_of_even`), higher-order Wirtinger and second-order stability inequalities with full equality characterizations (`discrete_wirtinger_Q`, `discrete_wirtinger_lambda`, `discrete_wirtinger_S`, `discrete_wirtinger_Q_stab`, `discrete_wirtinger_S_stab`), and trigonometric autocorrelation rigidity on `ℤ` (`autocorrelation_eq_zero_at_most_one_nonzero`).
2. **Polygonal Forms & Discrete Isoperimetric Inequalities (`PolygonalForms.lean`, `PolygonalIsoperimetric.lean`)**:
   - Defines polygonal invariants `polygonalSumSqSides`, `polygonalSignedArea`, `polygonalPerimeter`, `polygonalTangent`, `polygonalCurvature`, and `IsPolygonalForm` (witnessed by `isPolygonalForm_finInner` / `instIsPolygonalFormFinInner`) with diagonalization `isPolygonalForm_diag`.
   - Proves Proposition 5 (`polygonal_wirtinger_identity`), Theorems 2 and 3 (`discrete_chakerian_tan`, `discrete_chakerian_sin`), Corollary 1 without centroid-zero assumption (`equilateral_isoperimetric`), higher-order polygonal isoperimetric inequalities and rigidity (`discrete_higher_isoperimetric`, `discrete_higher_isoperimetric_even_upper`, `discrete_higher_isoperimetric_odd_lower`, `discrete_higher_perimeter_even`, `discrete_higher_perimeter_even_eq_iff` under the sharp anti-aliasing bound `4 * m < k`), and explicit `m = 1, 2, 3` cases (Remark 2).
3. **Smooth Higher-Order Wirtinger & Isoperimetric Inequalities (`SmoothIsoperimetric.lean`)**:
   - Unconditionally proves Proposition 6 (Kwong–Lee Proposition 1, `smooth_higher_wirtinger` and `smooth_higher_wirtinger_eq_iff`) under standard Lean axioms via `TauCeti.fourierCoeffOn_iteratedDeriv` and `hasSum_sq_fourierCoeffOn` in `Papers.arxiv_2111_13352.PlaneCurve`.
   - Models the enclosed planar domain via `TauCeti.filledHull` (`enclosedDomain`, `enclosedArea`), identifies `enclosedArea` with `TauCeti.signedArea` via `TauCeti.Contour.jordanSign`, proves Theorem 5 (`smooth_higher_isoperimetric` with scaling exponent `2l - 3` and circle rigidity `smooth_higher_isoperimetric_eq_iff`), derives Chakerian (`chakerian_isoperimetric`) and Kwong–Lee (`kwong_lee_isoperimetric`), and supplies concrete intended-domain witnesses (`witnessCircle` of length `4π` and `Papers.arxiv_2111_13352.IsoperimetricErrata.erratumCurve`).
4. **Higher-Order Chernoff Inequalities (`ChernoffOperators.lean`, `ChernoffInequality.lean`)**:
   - Defines the generalized width `generalizedWidth`, averaged shift operator `chernoffShiftOp`, curvature operator `supportCurvOp`, higher-order evolute curves `evoluteCurve`, and algebraic area/mixed-area functionals `algAreaCurve`, `algMixedAreaCurve` in `Papers.arxiv_2111_13352.ConvexBody`, bridging them to `ConvexBody.planarSupportCurve`, `TauCeti.signedArea`, and `TauCeti.filledHull`.
   - Establishes the spectrum `chernoffEig`, `(7.2)` (`integral_generalizedWidth_mul_shift`), the even-order width identity (`integral_generalizedWidth_sq`), `(7.1)` (`integral_chernoff_operator_nonneg`), odd/even Theorem 6 (`higher_chernoff_odd`, `higher_chernoff_even`) with circle rigidity under strict convexity, Ou–Pan (`ou_pan_chernoff`) and classical Chernoff (`classical_chernoff`) corollaries, `ConvexBody` specializations, and concrete witnesses (`shiftedCircleSupport`, `ovalSupport`).
5. **Counterexamples & Convention Checks (`Errata.lean`, `GeometricErrata.lean`)**:
   - Formalizes compiling Lean 4 counterexamples under standard axioms for the three v2 issues in `GeometricErrata.lean` and the `m = 0` positive-integer convention checks in `Errata.lean`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2111_13352.*`) |
|:--- |:--- |:--- |
| Sec. 1, Theorem 1 & `I₁` equality claim | `SmoothIsoperimetric.lean`, `GeometricErrata.lean` | `PlaneCurve.chakerian_isoperimetric`, `PlaneCurve.kwong_lee_isoperimetric`, `PlaneCurve.smooth_higher_isoperimetric`, `IsoperimetricErrata.not_intro_I1_pos_regular_eq_iff` |
| Sec. 3, Discrete Fourier calculus, `(3.1)`, `(3.2)`, `(3.3)`, polygonal forms | `DiscreteFourier.lean`, `PolygonalForms.lean` | `DiscreteFourier.omega`, `DiscreteFourier.regularKgon`, `DiscreteFourier.fourierCoeff`, `DiscreteFourier.fourier_expansion`, `DiscreteFourier.finL2Sq_iterCycDiff_eq`, `DiscreteFourier.polygonalSumSqSides`, `DiscreteFourier.polygonalSignedArea`, `DiscreteFourier.IsPolygonalForm`, `DiscreteFourier.isPolygonalForm_diag` |
| Sec. 4, Propositions 1, 2, 3, 4 | `DiscreteWirtinger.lean`, `Errata.lean` | `DiscreteFourier.discrete_wirtinger_Q`, `DiscreteFourier.discrete_wirtinger_lambda`, `DiscreteFourier.discrete_wirtinger_S`, `DiscreteFourier.discrete_wirtinger_Q_stab`, `DiscreteFourier.discrete_wirtinger_S_stab`, `IsoperimetricErrata.not_propStab_discrete_two_m_zero` |
| Sec. 5, Proposition 5, Theorems 2, 3, 4, Corollary 1, Lemma 1, Remark 1, Corollary 2, Remark 2 | `DiscreteWirtinger.lean`, `PolygonalForms.lean`, `PolygonalIsoperimetric.lean`, `Errata.lean`, `GeometricErrata.lean` | `DiscreteFourier.polygonal_wirtinger_identity`, `DiscreteFourier.discrete_chakerian_tan`, `DiscreteFourier.equilateral_isoperimetric`, `DiscreteFourier.discrete_chakerian_sin`, `DiscreteFourier.discrete_higher_isoperimetric`, `DiscreteFourier.discrete_higher_perimeter_even`, `DiscreteFourier.discrete_higher_perimeter_even_eq_iff`, `DiscreteFourier.autocorrelation_eq_zero_at_most_one_nonzero`, `DiscreteFourier.discrete_chakerian_stability_m2` |
| Sec. 6, Proposition 6 & Theorem 5 | `SmoothIsoperimetric.lean`, `Errata.lean` | `PlaneCurve.smooth_higher_wirtinger`, `PlaneCurve.smooth_higher_wirtinger_eq_iff`, `PlaneCurve.enclosedArea_eq_signedArea`, `PlaneCurve.smooth_higher_isoperimetric`, `PlaneCurve.smooth_higher_isoperimetric_eq_iff`, `IsoperimetricErrata.not_smoothThm_ineq_m_zero` |
| Sec. 7, `(7.1)`, `(7.2)`, `(7.3)`, Theorem 6 | `ChernoffOperators.lean`, `ChernoffInequality.lean`, `Errata.lean` | `ConvexBody.generalizedWidth`, `ConvexBody.chernoffShiftOp`, `ConvexBody.evoluteCurve`, `ConvexBody.algAreaCurve_eq_enclosedArea`, `ConvexBody.integral_generalizedWidth_mul_shift`, `ConvexBody.integral_generalizedWidth_sq`, `ConvexBody.integral_chernoff_operator_nonneg`, `ConvexBody.higher_chernoff_odd`, `ConvexBody.higher_chernoff_even`, `ConvexBody.ou_pan_chernoff`, `ConvexBody.classical_chernoff`, `IsoperimetricErrata.not_chernoff_m_zero_circle_equality_iff` |

## Module Breakdown

| Module | Namespace |
|:--- |:--- |
| `Papers/arxiv_2111_13352/DiscreteFourier.lean` | `Papers.arxiv_2111_13352.DiscreteFourier` |
| `Papers/arxiv_2111_13352/DiscreteWirtinger.lean` | `Papers.arxiv_2111_13352.DiscreteFourier` |
| `Papers/arxiv_2111_13352/PolygonalForms.lean` | `Papers.arxiv_2111_13352.DiscreteFourier` |
| `Papers/arxiv_2111_13352/PolygonalIsoperimetric.lean` | `Papers.arxiv_2111_13352.DiscreteFourier` |
| `Papers/arxiv_2111_13352/SmoothIsoperimetric.lean` | `Papers.arxiv_2111_13352.PlaneCurve` |
| `Papers/arxiv_2111_13352/ChernoffOperators.lean` | `Papers.arxiv_2111_13352.ConvexBody` |
| `Papers/arxiv_2111_13352/ChernoffInequality.lean` | `Papers.arxiv_2111_13352.ConvexBody` |
| `Papers/arxiv_2111_13352/Errata.lean` | `Papers.arxiv_2111_13352.IsoperimetricErrata` |
| `Papers/arxiv_2111_13352/GeometricErrata.lean` | `Papers.arxiv_2111_13352.IsoperimetricErrata` |
| `Papers/arxiv_2111_13352.lean` | Root umbrella (`Papers.arxiv_2111_13352`) |
