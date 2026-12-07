# Loxodromes on Twisted Surfaces in Lorentz-Minkowski 3-Space (`arXiv:2111.11147`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ahmet Kazan and Mustafa Altın, *"Loxodromes on Twisted Surfaces in Lorentz-Minkowski 3-Space"* (`arXiv:2111.11147`, submitted 2021-11-22, initial version `v1`).

## Source & Attribution

- **Title**: *Loxodromes on Twisted Surfaces in Lorentz-Minkowski 3-Space*
- **Author(s)**: Ahmet Kazan, Mustafa Altın
- **Copyright**: Copyright © 2021 Ahmet Kazan, Mustafa Altın (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.11147 (`arXiv:2111.11147v1`, `v1`, 2021-11-22); arXiv math.DG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate derivations, main theorems (Theorems 1–5), `b = 0` specializations, §4 visualizations/examples (Examples 1–7), joint non-vacuity checks, and source-discrepancy counterexamples are proved in Lean 4 under **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.

- **Repaired printing discrepancies**: Minor algebraic/printing discrepancies in Eq. `(3.16)`, Theorem 2 (`Eq. (3.3)`), Theorem 3 (`Eq. (3.10)`), Theorem 4 (`Eq. (3.17)`), and Example 5 (`Eq. (4.7)`) are each refuted by explicit counterexample theorems under standard Lean axioms and replaced by their exact repaired formulas in [Formalization Notes](#formalization-notes).
- **Angle orientation conventions (§1–§2)**: Equations `(1.5)`–`(1.7)` in §1 use the paper's positive-inner-product / same-time-cone representative convention, while §2 Eqs. `(2.5)` and `(2.7)` introduce `ε = ±1` (taking `|⟨·, ·⟩|`) and Eq. `(2.9)` keeps the same-cone convention; these orientation hypotheses are preserved explicitly in `Basic.lean` and `PaperLib.Geometry.PseudoRiemannian.LorentzianAngle`.
- **Figures 1–4**: `fig1.eps`–`fig4.eps` (and their `.png` renders in `arXiv:2111.11147`) were inspected and confirmed to be Mathematica 3D surface plots of Examples 1–7 showing meridians (red) and loxodromes (blue); they introduce no definitions or theorem claims beyond §4.

## Module Map

### Paper-Independent Infrastructure (`PaperLib/`)

- [`PaperLib/Geometry/PseudoRiemannian/LorentzianAngle.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/PseudoRiemannian/LorentzianAngle.lean) — Two-vector Gram determinant causal characterizations, reverse Cauchy–Schwarz in $E_1^m$, and existence/uniqueness for the four Lorentzian angle regimes `(1.4)`–`(1.7)`.

### Paper Modules (`Papers.arxiv_2111_11147`)

- [`Papers/arxiv_2111_11147.lean`](Papers/arxiv_2111_11147/) — Root re-export of all paper modules.
- [`Basic.lean`](Papers/arxiv_2111_11147/Basic.lean) — §§1–2: $E_1^3$ inner product & norm, Lorentzian rotations (`rotZ`, `rotX`, `rotY`), arc length, `(1.4)`–`(1.7)` specializations, first fundamental form (`g11`, `g12`, `g22`, `surfaceDet`), surface/meridian causal classifications, `IsLoxodromeAt`, equations `(2.1)`–`(2.10)`, and Theorem 1 (`Eqs. (2.11)–(2.12)`: `general_loxodrome_ode`, `general_loxodrome_ode_of_g12_zero`).
- [`TypeOne.lean`](Papers/arxiv_2111_11147/TypeOne.lean) — §3.1: Type-I twisted surface parametrization `(1.1)` / `(3.1)`, rotation formula, differentiability, first fundamental form `(3.2)`, repaired Theorem 2 (`Eq. (3.3)`: `typeI_loxodrome_ode`), and `b = 0` specialization `(3.4)`–`(3.7)`.
- [`TypeTwo.lean`](Papers/arxiv_2111_11147/TypeTwo.lean) — §3.2: Type-II twisted surface parametrization `(1.2)` / `(3.8)`, rotation formula, differentiability, first fundamental form `(3.9)`, repaired Theorem 3 (`Eq. (3.10)`: `typeII_loxodrome_ode`), and `b = 0` specialization `(3.11)`–`(3.14)`.
- [`TypeThree.lean`](Papers/arxiv_2111_11147/TypeThree.lean) — §3.3: Type-III twisted surface parametrization `(1.3)` / `(3.15)`, rotation formula, differentiability, repaired first fundamental form `(3.16)`, repaired Theorem 4 (`Eq. (3.17)`: `typeIII_loxodrome_ode`), and `b = 0` specialization `(3.18)`–`(3.20)`.
- [`ExamplesI.lean`](Papers/arxiv_2111_11147/ExamplesI.lean) — §4, Examples 1–3 (`Eqs. (4.1)–(4.5)`): coordinate formulas, causal types, `IsLoxodromeAt`, ranges, certified endpoint bounds, exact arc lengths, and numerical approximations.
- [`ExamplesII.lean`](Papers/arxiv_2111_11147/ExamplesII.lean) — §4, Examples 4–5 (`Eqs. (4.6)–(4.7)`): coordinate formulas, causal types, `IsLoxodromeAt`, ranges, numerical bounds, `ex5_range_erratum`, exact arc lengths, and numerical approximations.
- [`ExamplesIII.lean`](Papers/arxiv_2111_11147/ExamplesIII.lean) — §4, Examples 6–7 (`Eqs. (4.8)–(4.9)`): coordinate formulas, causal types, `IsLoxodromeAt`, ranges, numerical bounds, exact arc lengths, and numerical approximations.
- [`Unified.lean`](Papers/arxiv_2111_11147/Unified.lean) — §3 Theorem 5 (`Eq. (3.21)`): unified `b = 0` loxodrome differential equation (`unified_twisted_loxodrome_b_zero`), causal-signature exclusions when `b = 0` (`isAdmissibleBZeroCausal_of_isLoxodromeAt`), and joint non-vacuity across all admissible `(t, p, q, r)` (`exists_twisted_loxodrome_all_admissible_types`).
- [`SourceErrata.lean`](Papers/arxiv_2111_11147/SourceErrata.lean) — Explicit counterexamples under standard Lean axioms refuting the literal printed formulas in Eq. `(3.16)`, Theorem 2 (`Eq. (3.3)`), Theorem 3 (`Eq. (3.10)`), and Theorem 4 (`Eq. (3.17)`).

## Formalization Notes

This note records all statement discrepancies identified during formalization of Ahmet Kazan and Mustafa Altın, *"Loxodromes on Twisted Surfaces in Lorentz-Minkowski 3-Space"* (`arXiv:2111.11147`, 2021-11-22, initial version `v1`; compiled source: `Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex`). Each discrepancy is local and repairable: every literal printed formula is refuted by an explicit counterexample theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and the corrected statement is proved in full.

---

### 1. Equation `(3.16)`: Typo in Type-III First Fundamental Form Coefficient `g₁₁`

- **Source location**: `Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex:657` (and repeated verbatim in Theorem 4 `Eq. (3.17)` on lines `681`, `689`, `698`, `713`).
- **Printed expression**: The final term inside `g₁₁ = S / 2` is printed as `4 f cos(bx) (-a + g cosh(bx))` (`printedTypeIIIS` in `SourceErrata.lean`).
- **Discrepancy & repair**: Direct differentiation of `Ω(x, y)` in Eq. `(3.15)` yields `4 f cos(bx) (-a + g sin(bx))` (`typeIIIS`), not `cosh(bx)`.
- **Counterexample (standard Lean axioms)**: `Papers.arxiv_2111_11147.printedTypeIII_g11_erratum` in [`SourceErrata.lean`](Papers/arxiv_2111_11147/SourceErrata.lean) exhibits `f = id`, `g = fun _ ↦ 1`, `a = 0`, `b = 1`, `x = 0`, `y = 1`, where `g11 (typeIIISurface f g a b) x y ≠ printedTypeIIIS f g a b x y / 2`.
- **Repaired theorem**: `Papers.arxiv_2111_11147.typeIII_g11` in [`TypeThree.lean`](Papers/arxiv_2111_11147/TypeThree.lean).

---

### 2. Theorem 2 (`Eq. (3.3)`): Radicand Sign/Factoring and Denominator Factoring on Type-I Surfaces

- **Source location**: `Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex:425–474` (Eq. `(3.3)`).
- **Printed expression**: Setting `S = 2 g₁₁` (`typeIS`), `W = f'(y) g(y) - f(y) g'(y)`, and `D₂ = f'(y)² - g'(y)²`, Eq. `(3.3)` prints the radicand `p (2 b² W² - D₂) S / 2` and denominator `(2 b² W² - q r D₂ (-p A² + q r)) S` (`printedTypeILoxodromeRHS` in `SourceErrata.lean`).
- **Discrepancy & repair**: Substituting `g₁₁ = S / 2`, `g₁₂ = b W`, and `g₂₂ = D₂` into Theorem 1 (`Eq. (2.11)`) gives
  - numerator determinant factor `p (g₁₁ g₂₂ - g₁₂²) = p (D₂ S - 2 b² W²) / 2` (since `S` multiplies only `D₂` and the sign is opposite to `2 b² W² - D₂`), and
  - denominator `2 (g₁₂² - q r g₁₁ g₂₂ (-p A² + q r)) = 2 b² W² - q r D₂ (-p A² + q r) S` (since `S` does not factor out of `2 b² W²`).
  (Both errors vanish only at `b = 0` up to the sign flip inside the radicand, which reverses the sign under `p`.)
- **Counterexamples (standard Lean axioms)**: `Papers.arxiv_2111_11147.printedTheorem2_ode_erratum_b_zero`, `printedTheorem2_ode_erratum_b_one` (a twisted `b = 1` loxodrome witness where both true and printed radicands are strictly positive and the printed denominator is nonzero), and `printedTheorem2_ode_erratum` in [`SourceErrata.lean`](Papers/arxiv_2111_11147/SourceErrata.lean).
- **Repaired theorem**: `Papers.arxiv_2111_11147.typeI_loxodrome_ode` in [`TypeOne.lean`](Papers/arxiv_2111_11147/TypeOne.lean).

---

### 3. Theorem 3 (`Eq. (3.10)`): Radicand Sign/Factoring and Denominator Factoring on Type-II Surfaces

- **Source location**: `Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex:547–596` (Eq. `(3.10)`).
- **Printed expression**: With `S = 2 g₁₁` (`typeIIS`), `W = f'(y) g(y) - f(y) g'(y)`, and `D₂ = f'(y)² - g'(y)²`, Eq. `(3.10)` prints the same mis-factored radicand `p (2 b² W² - D₂) S / 2` and mis-factored denominator `(2 b² W² - q r D₂ (-p A² + q r)) S` (`printedTypeIILoxodromeRHS` in `SourceErrata.lean`).
- **Discrepancy & repair**: The true radicand is `p (D₂ S - 2 b² W²) / 2` and the true denominator is `2 b² W² - q r D₂ (-p A² + q r) S`.
- **Counterexamples (standard Lean axioms)**: `Papers.arxiv_2111_11147.printedTheorem3_ode_erratum_b_zero`, `printedTheorem3_ode_erratum_b_one` (`b = 1` with strictly positive true and printed radicands and nonzero printed denominator), and `printedTheorem3_ode_erratum` in [`SourceErrata.lean`](Papers/arxiv_2111_11147/SourceErrata.lean).
- **Repaired theorem**: `Papers.arxiv_2111_11147.typeII_loxodrome_ode` in [`TypeTwo.lean`](Papers/arxiv_2111_11147/TypeTwo.lean).

---

### 4. Theorem 4 (`Eq. (3.17)`): Combined `cosh(bx)` Metric Typo and Radicand/Denominator Factoring on Type-III Surfaces

- **Source location**: `Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex:669–718` (Eq. `(3.17)`).
- **Printed expression**: Equation `(3.17)` repeats the `cosh(bx)` typo from Eq. `(3.16)` in `S` (`printedTypeIIIS`), reverses the inner sign and factors `S` out of `2 b² (f g' - f' g)²` in the radicand, and factors `S` out of `2 b² (f g' - f' g)²` in the denominator (`printedTypeIIILoxodromeRHS` in `SourceErrata.lean`).
- **Discrepancy & repair**: Using the corrected `S = typeIIIS f g a b x y`, `W = f g' - f' g`, and `D₂ = f'² + g'²`, the true radicand is `p (D₂ S - 2 b² W²) / 2` and the true denominator is `2 b² W² - q r D₂ (-p A² + q r) S`.
- **Counterexamples (standard Lean axioms)**: `Papers.arxiv_2111_11147.printedTheorem4_ode_erratum_b_zero`, `printedTheorem4_ode_erratum_b_one` (`b = 1` with strictly positive true and printed radicands and nonzero printed denominator), and `printedTheorem4_ode_erratum` in [`SourceErrata.lean`](Papers/arxiv_2111_11147/SourceErrata.lean).
- **Repaired theorem**: `Papers.arxiv_2111_11147.typeIII_loxodrome_ode` in [`TypeThree.lean`](Papers/arxiv_2111_11147/TypeThree.lean).

---

### 5. Section 4, Example 5: Sign Typo in Printed Lower Endpoint of `y`

- **Source location**: `Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex:880`.
- **Printed claim**: `y ∈ (-0.139407, 7.17324)` on `x ∈ (-0.2, 0.2)` for `θ = 10`.
- **Discrepancy & repair**: Solving Eq. `(2.10)` with `y(0) = 1` gives `ex5Y 10 x = exp(∫₀ˣ √(100 - sinh(10t)²) tanh 10 dt) > 0` everywhere (`ex5_pos`), matching the paper's reported upper endpoint `7.17324` (`≈ 1 / 0.139407`) and arc length `0.000638671 ≈ (7.17324 - 0.139407) / sinh 10`. The lower endpoint is `+0.139407... ∈ (0.135, 0.145)`, not `-0.139407`.
- **Counterexample (standard Lean axioms)**: `Papers.arxiv_2111_11147.ex5_range_erratum` in [`ExamplesII.lean`](Papers/arxiv_2111_11147/ExamplesII.lean) proves `0 ∈ Set.Ioo (-0.139407) 7.17324` while every value in `(ex5Y 10) '' Set.Ioo (-0.2) 0.2` satisfies `0.135 < y`, so `(ex5Y 10) '' Set.Ioo (-0.2) 0.2 ≠ Set.Ioo (-0.139407) 7.17324`.
- **Repaired theorems**: `Papers.arxiv_2111_11147.ex5_pos`, `ex5_range`, `ex5_range_approx` in [`ExamplesII.lean`](Papers/arxiv_2111_11147/ExamplesII.lean).

---

### 6. Section 4, Examples 2 and 3: Prose Slip (`spacelike` vs. `timelike` Loxodrome)

- **Source location**: `Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex:831–834` (Example 2) and `844–847` (Example 3).
- **Printed prose**: Lines `831` and `844` correctly state that the loxodrome is **timelike** (`q = -1`, on a timelike surface `p = -1` with spacelike meridian `r = 1`, i.e., `p = -1` and `qr = -1`, using the hyperbolic ODE Eq. `(2.8)` / Eq. `(2.11)`), and the reported arc lengths (`0.00341117` and `0.000570512`) match the exact timelike arc lengths (`ex2_arcLength_approx`, `ex3_arcLength_approx`). However, lines `833` and `846` erroneously refer in prose to the arc length of *"the spacelike loxodrome"*.
- **Formal verification**: `Papers.arxiv_2111_11147.ex2_isLoxodrome` and `ex3_isLoxodrome` in [`ExamplesI.lean`](Papers/arxiv_2111_11147/ExamplesI.lean) prove both `IsLoxodromeAt ... (-1) (-1) 1 10` and `¬ IsSpacelikeVec minkowski3Bilin (deriv ...)` for both curves.
